// Whole-host Darwin CPU intervals. The first iostat row is since boot and is
// retained but excluded from interval utilization. This never selects a worker count.
import {spawn} from 'node:child_process';
import {createWriteStream,appendFileSync} from 'node:fs';
import {join} from 'node:path';
import {performance} from 'node:perf_hooks';
import {finished} from 'node:stream/promises';
export function parseIostatLine(line){
 const values=line.trim().split(/\s+/).map(Number);
 if(values.length<6||values.some(n=>!Number.isFinite(n)))return null;
 const[userPercent,systemPercent,idlePercent,load1,load5,load15]=values.slice(-6);
 if([userPercent,systemPercent,idlePercent].some(n=>n<0||n>100)||Math.abs(userPercent+systemPercent+idlePercent-100)>2)return null;
 return{userPercent,systemPercent,idlePercent,busyPercent:100-idlePercent,load1,load5,load15};
}
export function startHostCpu(directory,{intervalSeconds=1}={}){
 if(process.platform!=='darwin')return{pid:null,stop:async()=>({supported:false})};
 const raw=createWriteStream(join(directory,'host-iostat.raw.log')),errors=createWriteStream(join(directory,'host-iostat.stderr.log'));
 const started=performance.now(),samples=[];let buffer='',stopping=false,error;
 const child=spawn('/usr/sbin/iostat',['-d','-C','-U','-n','0','-w',String(intervalSeconds)],{stdio:['ignore','pipe','pipe']});
 child.stdout.pipe(raw);child.stderr.pipe(errors);
 child.stdout.on('data',chunk=>{buffer+=chunk.toString();const lines=buffer.split('\n');buffer=lines.pop();for(const line of lines){const parsed=parseIostatLine(line);if(parsed){const sample={elapsedMs:performance.now()-started,sinceBoot:samples.length===0,...parsed};samples.push(sample);appendFileSync(join(directory,'host-cpu-intervals.jsonl'),JSON.stringify(sample)+'\n');}}});
 child.on('error',e=>{error=String(e);});
 const closed=new Promise(resolve=>child.on('close',(status,signal)=>{if(!stopping)error??=`unexpected iostat exit status=${status} signal=${signal}`;resolve({status,signal});}));
 return{pid:child.pid,stop:async()=>{stopping=true;child.kill('SIGTERM');const timer=setTimeout(()=>child.kill('SIGKILL'),1000);const exit=await closed;clearTimeout(timer);await Promise.all([finished(raw),finished(errors)]);const intervals=samples.filter(s=>!s.sinceBoot);return{supported:true,source:'Darwin iostat host CPU intervals',intervalSeconds,firstSinceBootExcluded:true,intervals:intervals.length,meanBusyPercent:intervals.length?intervals.reduce((n,s)=>n+s.busyPercent,0)/intervals.length:null,minBusyPercent:intervals.length?Math.min(...intervals.map(s=>s.busyPercent)):null,maxBusyPercent:intervals.length?Math.max(...intervals.map(s=>s.busyPercent)):null,error,exit,complete:!error&&intervals.length>0};}};
}
