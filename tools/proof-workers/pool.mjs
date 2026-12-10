// Generic dependency/lock prototype; not integrated into the proof/full gate.
import {spawn} from 'node:child_process';
import {mkdirSync, existsSync, writeFileSync, appendFileSync, readdirSync, readFileSync, createWriteStream} from 'node:fs';
import {join, resolve, isAbsolute} from 'node:path';
import {pathToFileURL} from 'node:url';
import {performance} from 'node:perf_hooks';
import {cpus} from 'node:os';
import {finished as streamFinished} from 'node:stream/promises';
import {aggregateLeanAccounting,checkedPids,wrappedLeanRows} from './darwin-time.mjs';
import {startHostCpu} from './host-cpu.mjs';
import {sampleProcesses,sampleProcessState,selectBackground,hostPressure,summarizePressure} from './resources.mjs';

export function validateManifest(manifest) {
  if (manifest.version !== 1 || !Array.isArray(manifest.tasks) || !manifest.tasks.length) throw Error('Nonempty version1 tasks required');
  const ids = new Set();
  for (const task of manifest.tasks) {
    if (!/^[a-zA-Z0-9_-]+$/.test(task.id) || ids.has(task.id)) throw Error('Invalid/duplicate task ID');
    ids.add(task.id);
    if (!Array.isArray(task.argv) || !task.argv.length || !task.argv.every(x => typeof x === 'string')) throw Error('argv must be explicit strings');
    if (!isAbsolute(task.cwd)) throw Error('Absolute task cwd required');
    if (!Array.isArray(task.deps) || !Array.isArray(task.locks)) throw Error('Explicit deps/locks required');
  }
  const done = new Set();
  while (done.size < ids.size) {
    const ready = manifest.tasks.filter(t => !done.has(t.id) && t.deps.every(d => done.has(d)));
    if (!ready.length) throw Error('Unknown dependency or cycle');
    ready.forEach(t => done.add(t.id));
  }
}
export function launcherRecords(directory) {
  const location = join(directory, 'lean-invocations');
  return existsSync(location) ? readdirSync(location).map(id => existsSync(join(location, id, 'record.json')) ? JSON.parse(readFileSync(join(location, id, 'record.json'), 'utf8')) : {id, complete: false}) : [];
}
export function invocationMultiset(records, pathReplacements = []) {
  const canonical = text => pathReplacements.reduce((value, [from, to]) => value.replaceAll(from, to), String(text));
  return records.map(r => JSON.stringify({checkId: r.checkId, command: r.command ? canonical(r.command) : null, argv: r.argv.map(canonical), inputs: (r.inputHashes ?? []).map(v => ({...v, path: canonical(v.path)})).sort((a,b)=>a.path.localeCompare(b.path)), status: r.status, signal: r.signal, invalid: r.invalid})).sort();
}
export async function runPool(manifest, {workers = 1, directory, sampleMs = 250, collectHost = false,sampleFunction=sampleProcessState} = {}) {
  validateManifest(manifest);
  if (![1, 2, 4].includes(workers)) throw Error('Worker setting must be1,2,4');
  if (!directory || existsSync(directory)) throw Error('A fresh output directory is required');
  mkdirSync(directory, {recursive: true});
  const started = performance.now(), events = [], active = new Map(), completed = new Set(), locks = new Set();
  const cleanupErrors=[],failed = new Map(), remaining = new Set(manifest.tasks.map(t => t.id));
  let invalidReason, maxActive = 0, aggregateSampledPeakKiB = 0, observedLeanPeak = 0;
  const peaks = new Map();
  const event = value => { const item = {elapsedMs: performance.now() - started, ...value}; events.push(item); appendFileSync(join(directory, 'events.jsonl'), JSON.stringify(item) + '\n'); };
  const stickyInvalid = () => existsSync(join(directory, 'invalid')) && readdirSync(join(directory, 'invalid')).length > 0;
  const hostBefore=collectHost?hostPressure():null,hostObservations=[];
  if(collectHost)writeFileSync(join(directory,'host-before.json'),JSON.stringify(hostBefore,null,2));
  const hostCpu=collectHost?startHostCpu(directory):null;
  let sampling = false;
  const hostTimer=collectHost?setInterval(()=>{const observation=hostPressure();hostObservations.push({parsed:observation.parsed});appendFileSync(join(directory,'host-samples.jsonl'),JSON.stringify({elapsedMs:performance.now()-started,...observation})+'\n');},1000):undefined;
  const sample = () => {
    if (sampling || active.size === 0) return;
    sampling = true;
    try {
      const state=sampleFunction(new Map([...active].map(([id,value])=>[id,value.child.pid]))),processes=state.owned;
      if(collectHost)appendFileSync(join(directory,'background-process-samples.jsonl'),JSON.stringify({elapsedMs:performance.now()-started,scope:'top20RSS plus top20 lifetimeCPU outside owned task descendants; cumulative counters retained',processes:selectBackground(state.background)})+'\n');
      const total = processes.reduce((n, p) => n + p.rssKiB, 0);
      aggregateSampledPeakKiB = Math.max(aggregateSampledPeakKiB, total);
      for (const row of processes) peaks.set(`${row.task}:${row.pid}`, Math.max(peaks.get(`${row.task}:${row.pid}`) ?? 0, row.rssKiB));
      const records = launcherRecords(directory);
      const leanPids = new Set(records.filter(r=>r.pid).map(r=>r.pid));
      const unwrapped = wrappedLeanRows(processes,records);
      if (unwrapped.length) invalidReason ??= 'observed Lean process bypassing checked launcher';
      const actualLean = processes.filter(p => leanPids.has(p.pid)).length;
      observedLeanPeak = Math.max(observedLeanPeak, actualLean);
      if (actualLean > workers) invalidReason ??= 'observed actual Lean process count exceeds worker bound';
      appendFileSync(join(directory, 'process-samples.jsonl'), JSON.stringify({elapsedMs: performance.now() - started, aggregateRssKiB: total, actualLean, processes}) + '\n');
    } catch (error) { invalidReason ??= `sampler failed: ${error.message}`; }
    sampling = false;
    if(invalidReason)pump();
  };
  const timer = setInterval(sample, sampleMs);
  function terminate(entry, signal) {
    const pid=entry.child.pid;
    if(!Number.isSafeInteger(pid)||pid<=1){invalidReason??='invalid worker PID during cleanup';return;}
    try{process.kill(-pid,signal);}catch(error){
      if(error.code==='ESRCH')return;
      invalidReason??=`process-group cleanup failed: ${error.code}`;
      cleanupErrors.push({pid,signal,code:error.code});
      // Do not let an asynchronous signal error crash the scheduler before its
      // invalid result/logs are retained. Try the owned direct child as well.
      try{entry.child.kill(signal);}catch(direct){cleanupErrors.push({pid,signal,code:direct.code});}
    }
  }

  let stopTimer;
  const groupExists = pid => { try { process.kill(-pid, 0); return true; } catch (error) { if (error.code === 'ESRCH') return false; throw error; } };
  async function drainGroup(entry) {
    if (!entry.child.pid || !groupExists(entry.child.pid)) return;
    invalidReason ??= `surviving descendants after ${entry.task.id}`;
    terminate(entry, 'SIGTERM');
    const deadline = performance.now()+500;
    while (groupExists(entry.child.pid) && performance.now()<deadline) await new Promise(resolve=>setTimeout(resolve,20));
    if (groupExists(entry.child.pid)) { terminate(entry, 'SIGKILL'); await new Promise(resolve=>setTimeout(resolve,50)); }
  }
  const launch = task => {
    remaining.delete(task.id); task.locks.forEach(lock => locks.add(lock));
    const stdout = createWriteStream(join(directory, `${task.id}.stdout.log`));
    const stderr = createWriteStream(join(directory, `${task.id}.stderr.log`));
    const child = spawn(task.argv[0], task.argv.slice(1), {cwd: task.cwd, detached: true, env: {...process.env, ...manifest.env, ...task.env, PROOF_RUN_DIRECTORY: directory, PROOF_TASK_ID: task.id, PROOF_LEAN_WORKERS: String(workers)}, stdio: ['ignore', 'pipe', 'pipe']});
    const entry = {child, task}; active.set(task.id, entry); maxActive = Math.max(maxActive, active.size);
    event({kind: 'started', id: task.id, pid: child.pid, argv: task.argv});
    child.stdout.pipe(stdout); child.stderr.pipe(stderr);
    child.on('error', error => { failed.set(task.id, `spawn: ${error.message}`); });
    const timeout = task.timeoutMs ? setTimeout(() => { invalidReason ??= `task timeout: ${task.id}`; terminate(entry, 'SIGTERM'); pump(); }, task.timeoutMs) : undefined;
    child.on('close', async (status, signal) => {
      clearTimeout(timeout);
      // Keep the task active until orphan process-group cleanup and log flush
      // finish, so detached descendants cannot escape early result completion.
      try { await drainGroup(entry); await Promise.all([streamFinished(stdout),streamFinished(stderr)]); }
      catch (error) { invalidReason ??= `cleanup/log failure: ${error.message}`; }
      active.delete(task.id); task.locks.forEach(lock => locks.delete(lock));
      if (status !== 0 || signal || failed.has(task.id)) failed.set(task.id, failed.get(task.id) ?? `status=${status} signal=${signal}`);
      else completed.add(task.id);
      event({kind: 'ended', id: task.id, status, signal});
      pump();
    });
  };
  let settle;
  const finished = new Promise(resolve => { settle = resolve; });
  function pump() {
    if (stickyInvalid()) invalidReason ??= 'checked launcher wrote sticky invalid marker';
    if (failed.size || invalidReason) {
      for (const entry of active.values()) terminate(entry, 'SIGTERM');
      if (active.size && !stopTimer) stopTimer = setTimeout(() => { for (const entry of active.values()) terminate(entry, 'SIGKILL'); }, 1500);
      if (!active.size) settle();
      return;
    }
    for (const task of manifest.tasks) {
      if (active.size >= workers) break;
      if (remaining.has(task.id) && task.deps.every(id => completed.has(id)) && task.locks.every(lock => !locks.has(lock))) launch(task);
    }
    if (!remaining.size && !active.size) settle();
  }
  const safety = setInterval(() => { if (stickyInvalid()) { invalidReason ??= 'checked launcher wrote sticky invalid marker'; pump(); } }, Math.min(sampleMs, 250));
  const signalHandlers = new Map(['SIGINT','SIGTERM','SIGHUP'].map(signal => [signal,()=>{invalidReason ??= `scheduler received ${signal}`;pump();}]));
  for (const [signal, handler] of signalHandlers) process.on(signal,handler);
  pump(); await finished;
  for (const [signal, handler] of signalHandlers) process.removeListener(signal,handler); clearInterval(timer); clearInterval(safety); clearInterval(hostTimer); clearTimeout(stopTimer);
  const hostCpuSummary=hostCpu?await hostCpu.stop():{supported:false};
  const invocations = launcherRecords(directory);
  if (invocations.some(r => !r.complete || r.invalid)) invalidReason ??= 'incomplete or invalid Lean invocation';
  if(manifest.expectedNamespaceCounts){
    const actual={};for(const record of invocations){const name=record.identity?.namespace??'UNCLASSIFIED';actual[name]=(actual[name]??0)+1;}
    const entries=value=>Object.entries(value).sort((a,b)=>a[0].localeCompare(b[0]));
    if(JSON.stringify(entries(actual))!==JSON.stringify(entries(manifest.expectedNamespaceCounts)))invalidReason??='independent source namespace inventory mismatch';
  }
  const actualChecks = invocations.map(r => r.checkId).sort();
  if (manifest.expectedChecks && JSON.stringify(actualChecks) !== JSON.stringify([...manifest.expectedChecks].sort())) invalidReason ??= 'check-identity multiset mismatch';
  const hostAfter=collectHost?hostPressure():null;
  if(collectHost)writeFileSync(join(directory,'host-after.json'),JSON.stringify(hostAfter,null,2));
  const leanAccounting=aggregateLeanAccounting(invocations,performance.now()-started);leanAccounting.hostLogicalCores=cpus().length;leanAccounting.leanCpuPercentOfHostCapacity=leanAccounting.leanCpuCoreEquivalents===null?null:100*leanAccounting.leanCpuCoreEquivalents/cpus().length;
  const result = {prototype: true, proofPerformanceEvidence: false, workers, valid: !invalidReason && !failed.size && completed.size === manifest.tasks.length, invalidReason, wallMs: performance.now() - started, maxActive, observedLeanPeak, aggregateSampledPeakKiB, sampledPerProcessPeakKiB: Object.fromEntries(peaks), sampleMs, cleanupErrors, hostCpu:hostCpuSummary,hostMemory:collectHost?summarizePressure(hostBefore,hostObservations,hostAfter):null,leanAccounting, completed: [...completed], skipped: [...remaining], failed: Object.fromEntries(failed), invocations, events};
  writeFileSync(join(directory, 'result.json'), JSON.stringify(result, null, 2));
  return result;
}
if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  const [manifestFile, directory, workers = '1'] = process.argv.slice(2);
  const result = await runPool(JSON.parse(readFileSync(manifestFile, 'utf8')), {directory: resolve(directory), workers: Number(workers)});
  console.log(JSON.stringify({valid: result.valid, prototype: true, proofPerformanceEvidence: false}));
  process.exitCode = result.valid ? 0 : 1;
}
