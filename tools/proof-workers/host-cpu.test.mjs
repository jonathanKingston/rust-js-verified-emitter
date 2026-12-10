// Parser and collector-lifecycle functionality, not laptop proof performance.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {mkdtempSync,rmSync,existsSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {parseIostatLine,startHostCpu} from './host-cpu.mjs';
import {selectBackground} from './resources.mjs';
test('host CPU parser distinguishes numeric intervals and excludes headers',()=>{
 assert.equal(parseIostatLine('us sy id 1m 5m 15m'),null);
 assert.deepEqual(parseIostatLine(' 10 20 70 1.1 2.2 3.3'),{userPercent:10,systemPercent:20,idlePercent:70,busyPercent:30,load1:1.1,load5:2.2,load15:3.3});
 assert.equal(parseIostatLine('90 90 90 0 0 0'),null);
});
test('background selection retains large idle process without treating it as owned',()=>{
 const rows=Array.from({length:30},(_,i)=>({pid:i,rssKiB:i===29?20000000:i,lifetimeCpuPercent:i===28?50:0}));
 const selected=selectBackground(rows);assert(selected.some(r=>r.pid===29));assert(selected.some(r=>r.pid===28));assert.equal(new Set(selected.map(r=>r.pid)).size,selected.length);
});
test('Darwin host collector starts and terminates only its own iostat child',{skip:process.platform!=='darwin'},async()=>{
 const directory=mkdtempSync(join(tmpdir(),'host-cpu-dummy-'));
 try{const collector=startHostCpu(directory);await new Promise(resolve=>setTimeout(resolve,100));const summary=await collector.stop();assert.equal(summary.supported,true);assert.throws(()=>process.kill(collector.pid,0));assert(existsSync(join(directory,'host-iostat.raw.log')));}
 finally{rmSync(directory,{recursive:true,force:true});}
});

test('pressure and swap are parsed without inventing RSS-based free memory',async()=>{
 const{parsePressure,summarizePressure}=await import('./resources.mjs');
 const before={memoryPressure:{raw:'System-wide memory free percentage: 94%'},swapUsage:{raw:'vm.swapusage: total = 2.00G used = 0.50G free = 1.50G'},vmStat:{raw:'page size of 16384 bytes\nPages free: 100.'}};
 const parsed=parsePressure(before);assert.equal(parsed.unallocatedFreePageBytes,1638400);assert.equal(parsed.swapUsedBytes,536870912);
 const after={...before,swapUsage:{raw:'used = 1.00G'},memoryPressure:{raw:'System-wide memory free percentage: 90%'}};
 const summary=summarizePressure(before,[],after);assert.equal(summary.swapUsedDeltaBytes,536870912);assert.equal(summary.minPressureFreeMetricPercent,90);
});
