// Preserve actual Lean argv. Resource/infrastructure failure invalidates a run
// independently of an old negative harness's handling of this command's exit.
import {spawn} from 'node:child_process';
import {randomUUID, createHash} from 'node:crypto';
import {performance} from 'node:perf_hooks';
import {diagnosticTracker} from './diagnostics.mjs';
import {literalIncludes} from './lean-inputs.mjs';
import {parseDarwinTime} from './darwin-time.mjs';
import {callerNamespace,invocationIdentity} from './identities.mjs';
import {mkdirSync, writeFileSync, createWriteStream, rmSync, existsSync, renameSync, readFileSync, statSync} from 'node:fs';
import {join, isAbsolute, resolve, dirname} from 'node:path';

const directory = process.env.PROOF_RUN_DIRECTORY;
const real = process.env.PROOF_REAL_LEAN;
if (!directory || !real || !isAbsolute(real) || resolve(real) === resolve(process.argv[1])) {
  console.error('Checked Lean launcher requires PROOF_RUN_DIRECTORY and an absolute distinct PROOF_REAL_LEAN.');
  process.exit(125);
}
const id = randomUUID(), output = join(directory, 'lean-invocations', id);
mkdirSync(output, {recursive: true});
function saveRecord() { const temp = join(output, 'record.tmp'); writeFileSync(temp, JSON.stringify(record, null, 2)); renameSync(temp, join(output, 'record.json')); }
const record = {id, checkId: process.env.PROOF_CHECK_ID ?? null, task: process.env.PROOF_TASK_ID ?? null, command: real, argv: process.argv.slice(2), cwd: process.cwd(), started: new Date().toISOString(), complete: false};
saveRecord();
let invalid = false, reason;
const diagnostics=diagnosticTracker(record);
const stdoutHash=createHash('sha256'),stderrHash=createHash('sha256');
function invalidate(message) {
  if (!invalid) {
    reason = message; invalid = true; record.invalid = true; record.reason = message; saveRecord();
    mkdirSync(join(directory, 'invalid'), {recursive: true});
    writeFileSync(join(directory, 'invalid', `${id}.json`), JSON.stringify({id, reason: message, task: record.task}));
    process.stderr.write(`CHECKED LEAN RUN INVALID: ${message}\n`);
  }
}
if(process.env.PROOF_IDENTITY_DIRECTORY){
  try{
    Object.assign(record,invocationIdentity({argv:record.argv,env:process.env,cwd:record.cwd,namespace:callerNamespace()}));
    if(record.unresolvedImports.length)invalidate('unresolved declared imports: '+record.unresolvedImports.join(','));
  }catch(error){invalidate('input/import identity failure: '+error.message);}
}else{
  // Lightweight dummy/prototype mode; real adapters enable the strict identity path.
  const inputPaths=new Set(JSON.parse(process.env.PROOF_INPUT_FILES??'[]'));
  for(const argument of record.argv){const path=resolve(argument);if(existsSync(path)&&statSync(path).isFile())inputPaths.add(path);}
  for(const input of [...inputPaths])if(String(input).endsWith('.lean'))for(const item of literalIncludes(readFileSync(input,'utf8')))inputPaths.add(resolve(dirname(input),item.value));
  record.inputHashes=[...inputPaths].sort().map(path=>{const bytes=readFileSync(path);return{path:resolve(path),sha256:createHash('sha256').update(bytes).digest('hex'),bytes:bytes.length};});
}
// Retain exact volatile source/JSON/include bytes before a mutation driver
// restores/deletes them. Content-addressed blobs are shared only within this run.
const blobs=join(directory,'input-blobs');mkdirSync(blobs,{recursive:true});
for(const input of record.inputHashes??[]){
  const content=readFileSync(input.path),blob=join(blobs,input.sha256);
  if(createHash('sha256').update(content).digest('hex')!==input.sha256)invalidate('input changed during identity capture');
  try{writeFileSync(blob,content,{flag:'wx'});}catch(error){if(error.code!=='EEXIST')throw error;}
  input.blob=blob;
}
saveRecord();
const stdout = createWriteStream(join(output, 'stdout.log'));
const stderr = createWriteStream(join(output, 'stderr.log'));
// Atomic run-owned slots enforce the bound even if a driver launches Lean concurrently.
const limit = Number(process.env.PROOF_LEAN_WORKERS ?? 1);
if (![1, 2, 4].includes(limit)) { invalidate('invalid Lean worker bound'); process.exit(125); }
const slots = join(directory, 'lean-slots'); mkdirSync(slots, {recursive: true});
let slot;
while (!slot) {
  if (existsSync(join(directory, 'invalid'))) { invalidate('run already invalid'); process.exit(125); }
  for (let n = 0; n < limit; n++) {
    const candidate = join(slots, String(n));
    try { mkdirSync(candidate); slot = candidate; break; }
    catch (error) { if (error.code !== 'EEXIST') throw error; }
  }
  if (!slot) await new Promise(resolve => setTimeout(resolve, 25));
}
record.slot = slot; record.acquiredEpochMs = performance.timeOrigin + performance.now();
const timed=process.platform==='darwin';
const timeFile=join(output,'darwin-time.txt'),pidFile=join(output,'lean.pid');
const bridge='printf "%s\\n" "$$" > "$PROOF_TIME_PID_FILE"; exec "$@"';
const command=timed?'/usr/bin/time':real;
const argv=timed?['-l','-p','-o',timeFile,'/bin/sh','-c',bridge,'_',real,...record.argv]:record.argv;
const child=spawn(command,argv,{env:{...process.env,PROOF_TIME_PID_FILE:pidFile},stdio:['inherit','pipe','pipe']});
if(timed)record.timeWrapperPid=child.pid;else record.pid=child.pid;
function capturePid(){if(timed&&!record.pid&&existsSync(pidFile)){const pid=Number(readFileSync(pidFile,'utf8').trim());if(Number.isSafeInteger(pid)&&pid>1){record.pid=pid;saveRecord();}}}
const pidTimer=timed?setInterval(capturePid,5):undefined;
record.accountingMode=timed?'darwin-time-wait4':'unsupported';
saveRecord();
for (const [stream, file, destination] of [[child.stdout, stdout, process.stdout], [child.stderr, stderr, process.stderr]]) {
  stream.on('data', data => {
    file.write(data); destination.write(data);
    (destination===process.stdout?stdoutHash:stderrHash).update(data);
    diagnostics.observe(data,destination===process.stdout?'stdout':'stderr');
    if (diagnostics.resource) invalidate('resource diagnostic');
    if (diagnostics.infrastructure) invalidate('missing/incompatible import or infrastructure diagnostic');
    if (diagnostics.fatalTool) invalidate('fatal/internal/unexpected exception diagnostic');
  });
}
child.on('error', error => invalidate(`spawn failure: ${error.message}`));
for (const signal of ['SIGINT', 'SIGTERM', 'SIGHUP']) process.on(signal, () => {
  invalidate(`launcher received ${signal}`); child.kill(signal);
});
let timer;
if (process.env.PROOF_LEAN_TIMEOUT_MS) {
  const ms = Number(process.env.PROOF_LEAN_TIMEOUT_MS);
  if (!Number.isFinite(ms) || ms <= 0) { invalidate('invalid timeout configuration'); child.kill('SIGTERM'); }
  else timer = setTimeout(() => { invalidate('launcher timeout'); child.kill('SIGTERM'); }, ms);
}
child.on('close', (status, signal) => {
  clearTimeout(timer);clearInterval(pidTimer);capturePid();
  if(timed){try{record.darwinTime=parseDarwinTime(readFileSync(timeFile,'utf8'));record.darwinTimeFile=timeFile;if(!record.pid)invalidate('timed Lean PID missing');}catch(error){invalidate('Darwin accounting failure: '+error.message);}}
  record.releasedEpochMs = performance.timeOrigin + performance.now();
  rmSync(slot, {recursive: true});
  if (signal || status === null || status >= 128 || status === 126 || status === 127) invalidate(`Lean process terminated: status=${status}, signal=${signal}`);
  record.status=status;record.signal=signal;
  record.failureCategory=diagnostics.classify(record);
  if(record.identity&&!record.failureCategory)invalidate('unclassified runtime/checking failure');
  record.complete = true; record.ended = new Date().toISOString(); record.status = status; record.signal = signal; record.invalid = invalid; record.reason = reason;
  saveRecord();
  let pending = 2;
  const done = () => { if (--pending === 0) { record.stdoutSha256=stdoutHash.digest('hex');record.stderrSha256=stderrHash.digest('hex');record.axiomLedgerLines=readFileSync(join(output,'stdout.log'),'utf8').split('\n').filter(line=>line.includes('depends on axioms:')||line.includes('does not depend on any axioms'));saveRecord();process.exitCode=invalid ? 125 : (status ?? 125); } };
  stdout.end(done); stderr.end(done);
});
