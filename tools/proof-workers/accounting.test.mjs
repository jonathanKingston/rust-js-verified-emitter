// Synthetic parsing plus real Darwin time(1) around a tiny Node dummy only.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,writeFileSync,readFileSync,rmSync} from 'node:fs';
import {join,dirname} from 'node:path';
import {tmpdir} from 'node:os';
import {fileURLToPath} from 'node:url';
import {parseDarwinTime,aggregateLeanAccounting,wrappedLeanRows} from './darwin-time.mjs';
import {runPool} from './pool.mjs';
const here=dirname(fileURLToPath(import.meta.url));
test('Darwin wait4 report parses CPU values and byte RSS; incomplete data fails',()=>{
 const report='real 1.23\nuser 0.45\nsys 0.06\n 8388608 maximum resident set size\n';
 const parsed=parseDarwinTime(report);assert.equal(parsed.maxRssBytes,8388608);assert.equal(parsed.userSeconds,0.45);assert.equal(parsed.systemSeconds,0.06);
 assert.throws(()=>parseDarwinTime('real 0.01\n'));
 const combined=aggregateLeanAccounting([{darwinTime:parsed},{darwinTime:parsed}],2000);
 assert.equal(combined.sumReportedMaxRssBytes,16777216);assert.equal(combined.allCommandsAccounted,true);assert.match(combined.aggregateBoundScope,/not an exact aggregate/);
});
test('timing wrapper parent does not produce false unwrapped Lean detection',()=>{
 const rows=[{pid:102,ppid:101,command:'/pinned/bin/lean'},{pid:202,ppid:201,command:'/foreign/bin/lean'}];
 assert.deepEqual(wrappedLeanRows(rows,[{timeWrapperPid:101}]).map(r=>r.pid),[202]);
 assert.deepEqual(wrappedLeanRows(rows,[{timeWrapperPid:101,pid:102},{pid:202}]),[]);
});
test('Darwin dummy preserves underlying argv and streams while retaining exact accounting',{skip:process.platform!=='darwin'},async()=>{
 const temp=mkdtempSync(join(tmpdir(),'proof-darwin-dummy-'));
 try{
  const fake=join(temp,'fake.mjs');writeFileSync(fake,"console.log('out');console.error('err');");
  const launcher=join(here,'lean-launcher.mjs');
  const driver=`const r=require('node:child_process').spawnSync(${JSON.stringify(process.execPath)},[${JSON.stringify(launcher)},${JSON.stringify(fake)}],{stdio:'inherit'});process.exit(r.status??1)`;
  const result=await runPool({version:1,env:{PROOF_REAL_LEAN:process.execPath},tasks:[{id:'timed',argv:[process.execPath,'-e',driver],cwd:here,deps:[],locks:[],timeoutMs:5000}]},{directory:join(temp,'run'),sampleMs:25});
  assert.equal(result.valid,true,JSON.stringify(result));const r=result.invocations[0];
  assert.deepEqual(r.argv,[fake]);assert.notEqual(r.timeWrapperPid,r.pid);assert(r.darwinTime.maxRssBytes>0);assert.equal(result.leanAccounting.allCommandsAccounted,true);
  const directory=join(temp,'run','lean-invocations',r.id);
  assert.equal(readFileSync(join(directory,'stdout.log'),'utf8'),'out\n');assert.equal(readFileSync(join(directory,'stderr.log'),'utf8'),'err\n');
 }finally{rmSync(temp,{recursive:true,force:true});}
});

test('started invocation without completed accounting cannot count as fully accounted',()=>{
 const report=parseDarwinTime('real 1.00\nuser 0.01\nsys 0.01\n 1000 maximum resident set size\n');
 const result=aggregateLeanAccounting([{complete:true,darwinTime:report},{complete:false}],1000);
 assert.equal(result.commands,1);assert.equal(result.allCommandsAccounted,false);
});
