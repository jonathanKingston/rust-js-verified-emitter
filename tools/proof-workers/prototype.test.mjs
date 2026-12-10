// Dummy processes only. These tests are not proof throughput measurements.
import {test} from 'node:test';
import {spawn} from 'node:child_process';
import assert from 'node:assert/strict';
import {mkdtempSync, writeFileSync, readFileSync, rmSync, existsSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join, dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {runPool, validateManifest, invocationMultiset} from './pool.mjs';
import {parseProcesses, ownedProcesses, cpuSeconds} from './resources.mjs';
const here = dirname(fileURLToPath(import.meta.url));
function area() { return mkdtempSync(join(tmpdir(), 'proof-pool-dummy-')); }
function task(id, code, deps = [], locks = []) { return {id, argv: [process.execPath, '-e', code], cwd: here, deps, locks, timeoutMs: 5000}; }

test('manifest rejects duplicate IDs, unknown dependencies and cycles', () => {
  assert.throws(() => validateManifest({version: 1, tasks: [task('a', ''), task('a', '')]}));
  assert.throws(() => validateManifest({version: 1, tasks: [task('a', '', ['missing'])]}));
  assert.throws(() => validateManifest({version: 1, tasks: [task('a', '', ['b']), task('b', '', ['a'])]}));
});
test('process-tree ownership deduplicates descendants and parses CPU time', () => {
  const rows = parseProcesses('10 1 200 00:01.25 5\n11 10 300 01:02 7\n12 11 400 00:00 1\n20 1 900 00:00 1');
  assert.equal(ownedProcesses(rows, new Map([['job', 10]])).reduce((n, r) => n + r.rssKiB, 0), 900);
  assert.equal(cpuSeconds('1-02:03:04'), 93784);
});
for (const workers of [1, 2, 4]) test(`dummy DAG and exclusive mutation lock with ${workers} workers`, async () => {
  const temp = area();
  try {
    const tasks = [task('prepare', ''), task('mutate_a', 'setTimeout(()=>{},40)', ['prepare'], ['certificate']), task('mutate_b', 'setTimeout(()=>{},40)', ['prepare'], ['certificate']), task('independent', 'setTimeout(()=>{},40)', ['prepare']), task('publish', '', ['mutate_a', 'mutate_b', 'independent'])];
    const result = await runPool({version: 1, tasks}, {workers, directory: join(temp, 'run'), sampleMs: 25});
    assert.equal(result.valid, true, JSON.stringify(result));
    assert(result.maxActive <= workers);
    const time = (id, kind) => result.events.find(e => e.id === id && e.kind === kind).elapsedMs;
    assert(time('mutate_a', 'ended') <= time('mutate_b', 'started'));
    assert(time('prepare', 'ended') <= time('independent', 'started'));
    assert(time('publish', 'started') >= time('independent', 'ended'));
    assert.equal(result.proofPerformanceEvidence, false);
  } finally { rmSync(temp, {recursive: true, force: true}); }
});
test('failure skips dependent task and invalidates run', async () => {
  const temp = area();
  try {
    const result = await runPool({version: 1, tasks: [task('fails', 'process.exit(9)'), task('later', '', ['fails'])]}, {directory: join(temp, 'run')});
    assert.equal(result.valid, false); assert.deepEqual(result.skipped, ['later']);
  } finally { rmSync(temp, {recursive: true, force: true}); }
});
for (const mode of ['resource', 'signal', 'import', 'timeout']) test(`swallowed ${mode} failure remains sticky invalid`, async () => {
  const temp = area();
  try {
    const fake = join(temp, 'fake.mjs');
    writeFileSync(fake, mode === 'resource' ? "console.error('error: maximum memory exceeded');process.exit(1)" : mode === 'import' ? "console.error('error: unknown module prefix Missing');process.exit(1)" : mode === 'timeout' ? "setTimeout(()=>{},1000)" : "process.kill(process.pid,'SIGTERM')");
    const launcher = join(here, 'lean-launcher.mjs');
    const driver = `require('node:child_process').spawnSync(${JSON.stringify(process.execPath)},[${JSON.stringify(launcher)},${JSON.stringify(fake)}]);process.exit(0)`;
    const result = await runPool({version: 1, env: {PROOF_REAL_LEAN: process.execPath, ...(mode==='timeout'?{PROOF_LEAN_TIMEOUT_MS:'20'}:{})}, tasks: [task('swallows', driver)]}, {directory: join(temp, 'run'), sampleMs: 25});
    assert.equal(result.valid, false); assert(result.invocations.some(r => r.invalid));
  } finally { rmSync(temp, {recursive: true, force: true}); }
});
test('ordinary checking rejection preserves exit and matches complete check identity', async () => {
  const temp = area();
  try {
    const fake = join(temp, 'fake.mjs'); writeFileSync(fake, "console.log('error: Type mismatch');process.exit(1)");
    const launcher = join(here, 'lean-launcher.mjs');
    const driver = `const r=require('node:child_process').spawnSync(${JSON.stringify(process.execPath)},[${JSON.stringify(launcher)},${JSON.stringify(fake)}]);if(r.status!==1)process.exit(4)`;
    const t = task('negative', driver); t.env = {PROOF_CHECK_ID: 'dummy-negative'};
    const result = await runPool({version: 1, expectedChecks: ['dummy-negative'], env: {PROOF_REAL_LEAN: process.execPath}, tasks: [t]}, {directory: join(temp, 'run'), sampleMs: 25});
    assert.equal(result.valid, true, JSON.stringify(result));
    assert.equal(result.invocations[0].status, 1);
  } finally { rmSync(temp, {recursive: true, force: true}); }
});
test('atomic launcher slots bound concurrent dummy children even inside one driver', async () => {
  const temp = area();
  try {
    const fake = join(temp, 'fake.mjs'); writeFileSync(fake, 'setTimeout(()=>{},80)');
    const launcher = join(here, 'lean-launcher.mjs');
    const driver = `const{spawn}=require('node:child_process');for(let i=0;i<4;i++)spawn(${JSON.stringify(process.execPath)},[${JSON.stringify(launcher)},${JSON.stringify(fake)}],{stdio:'inherit'});`;
    const result = await runPool({version: 1, env: {PROOF_REAL_LEAN: process.execPath}, tasks: [task('fanout', driver)]}, {workers: 2, directory: join(temp, 'run'), sampleMs: 25});
    assert.equal(result.valid, true, JSON.stringify(result)); assert.equal(result.invocations.length, 4);
    const edges = result.invocations.flatMap(r => [[r.acquiredEpochMs, 1], [r.releasedEpochMs, -1]]).sort((a,b)=>a[0]-b[0] || a[1]-b[1]);
    let occupied = 0, maximum = 0;
    for (const [, delta] of edges) { occupied += delta; maximum = Math.max(maximum, occupied); }
    assert(maximum <= 2); assert.equal(occupied, 0);
    assert(result.observedLeanPeak <= 2);
    assert(result.invocations.every(r => /[\/]lean-slots[\/][01]$/.test(r.slot) && r.complete));
  } finally { rmSync(temp, {recursive: true, force: true}); }
});
test('check multiplicity mismatch invalidates otherwise passing driver', async () => {
  const temp = area();
  try {
    const result = await runPool({version: 1, expectedChecks: ['absent'], tasks: [task('empty', '')]}, {directory: join(temp, 'run')});
    assert.equal(result.valid, false); assert.match(result.invalidReason, /identity/);
  } finally { rmSync(temp, {recursive: true, force: true}); }
});

test('invocation baseline comparison preserves input hashes, flags, results and multiplicity', () => {
  const record = {checkId:'proof',argv:['-j1','/run/a.lean'],inputHashes:[{path:'/run/a.lean',sha256:'abc',bytes:3}],status:0,signal:null,invalid:false};
  const other = JSON.parse(JSON.stringify(record)); other.argv[1]='/other/a.lean';other.inputHashes[0].path='/other/a.lean';
  assert.deepEqual(invocationMultiset([record],[['/run','%RUN%']]),invocationMultiset([other],[['/other','%RUN%']]));
  assert.notDeepEqual(invocationMultiset([record]),invocationMultiset([record,record]));
  other.inputHashes[0].sha256='def';assert.notDeepEqual(invocationMultiset([record]),invocationMultiset([other]));
  other.inputHashes[0].sha256='abc';other.argv[0]='-j2';assert.notDeepEqual(invocationMultiset([record]),invocationMultiset([other]));
});

test('include_str hashes resolve beside Lean input and stdout/stderr are preserved', async () => {
  const temp = area();
  try {
    const fake = join(temp,'Fake.lean');
    writeFileSync(join(temp,'payload.txt'),'exact input bytes');
    writeFileSync(fake,'// include_str "payload.txt"\nconsole.log("error: Type mismatch");console.error("separate stream");process.exit(1)');
    const launcher=join(here,'lean-launcher.mjs');
    const driver=`const r=require('node:child_process').spawnSync(${JSON.stringify(process.execPath)},[${JSON.stringify(launcher)},${JSON.stringify(fake)}],{encoding:'utf8'});if(r.status!==1||r.stdout!==${JSON.stringify('error: Type mismatch\n')}||r.stderr!==${JSON.stringify('separate stream\n')})process.exit(3)`;
    // cwd is here, deliberately different from Fake.lean's directory.
    const result=await runPool({version:1,env:{PROOF_REAL_LEAN:process.execPath},tasks:[task('streams',driver)]},{directory:join(temp,'run'),sampleMs:25});
    assert.equal(result.valid,true,JSON.stringify(result));
    assert(result.invocations[0].inputHashes.some(input=>input.path===join(temp,'payload.txt')));
    const folder=join(temp,'run','lean-invocations',result.invocations[0].id);
    assert.equal(readFileSync(join(folder,'stdout.log'),'utf8'),'error: Type mismatch\n');
    assert.equal(readFileSync(join(folder,'stderr.log'),'utf8'),'separate stream\n');
  }finally{rmSync(temp,{recursive:true,force:true});}
});

test('orphan descendants ignoring TERM are killed before result completion',async()=>{
  const temp=area();
  try{
    const pidFile=join(temp,'pid');
    const child=`process.on('SIGTERM',()=>{});require('node:fs').writeFileSync(${JSON.stringify(pidFile)},String(process.pid));setInterval(()=>{},1000)`;
    const driver=`const{spawn}=require('node:child_process');const c=spawn(${JSON.stringify(process.execPath)},['-e',${JSON.stringify(child)}],{stdio:'ignore'});c.unref();const timer=setInterval(()=>{if(require('node:fs').existsSync(${JSON.stringify(pidFile)}))clearInterval(timer)},10)`;
    const result=await runPool({version:1,tasks:[task('orphan',driver)]},{directory:join(temp,'run'),sampleMs:25});
    assert.equal(result.valid,false);assert.match(result.invalidReason,/descendant/);
    const pid=Number(readFileSync(pidFile,'utf8'));
    assert.throws(()=>process.kill(pid,0));
  }finally{rmSync(temp,{recursive:true,force:true});}
});

test('scheduler TERM drains active process group and writes invalid result',async()=>{
  const temp=area();
  let child;
  try{
    const pidFile=join(temp,'pid');
    const manifest=join(temp,'manifest.json'),run=join(temp,'run');
    const code=`require('node:fs').writeFileSync(${JSON.stringify(pidFile)},String(process.pid));setInterval(()=>{},1000)`;
    writeFileSync(manifest,JSON.stringify({version:1,tasks:[task('running',code)]}));
    child=spawn(process.execPath,[join(here,'pool.mjs'),manifest,run,'1'],{stdio:'ignore'});
    const exited=new Promise(resolve=>child.once('close',(status,signal)=>resolve({status,signal})));
    const deadline=Date.now()+3000;
    while(!existsSync(pidFile)&&Date.now()<deadline)await new Promise(resolve=>setTimeout(resolve,10));
    assert(existsSync(pidFile),'dummy worker did not start');
    child.kill('SIGTERM');
    assert.deepEqual(await exited,{status:1,signal:null});
    const result=JSON.parse(readFileSync(join(run,'result.json'),'utf8'));
    assert.equal(result.valid,false);assert.match(result.invalidReason,/scheduler received SIGTERM/);
    assert.throws(()=>process.kill(Number(readFileSync(pidFile,'utf8')),0));
  }finally{child?.kill('SIGKILL');rmSync(temp,{recursive:true,force:true});}
});
