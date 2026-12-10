// Darwin /usr/bin/time -l -p wait4 accounting, not sampled ps estimates.
// CPU values retain time(1)'s printed precision; RSS is Darwin ru_maxrss bytes.
export function parseDarwinTime(text){
 const field=name=>{const match=text.match(new RegExp('^'+name+'\\s+([0-9.]+)\\s*$','m'));if(!match)throw Error('Missing Darwin time '+name);return Number(match[1]);};
 const rss=text.match(/^\s*(\d+)\s+maximum resident set size\s*$/m);
 if(!rss)throw Error('Missing Darwin maximum resident set size');
 const result={source:'Darwin /usr/bin/time -l -p',realSeconds:field('real'),userSeconds:field('user'),systemSeconds:field('sys'),maxRssBytes:Number(rss[1]),cpuPrintedPrecisionSeconds:0.01,rssUnits:'bytes',scope:'timed shell exec bridge and Lean process, including its threads; raw wait4 report retained'};
 if(![result.realSeconds,result.userSeconds,result.systemSeconds,result.maxRssBytes].every(n=>Number.isFinite(n)&&n>=0))throw Error('Invalid Darwin accounting value');
 return result;
}
export function aggregateLeanAccounting(records,wallMs){
 const complete=records.filter(r=>r.darwinTime&&r.complete!==false);
 const perSlotMaxRssBytes={};for(const [index,record]of complete.entries()){const slot=record.slot?.split(/[\\/]/).pop()??`unassigned-${index}`;perSlotMaxRssBytes[slot]=Math.max(perSlotMaxRssBytes[slot]??0,record.darwinTime.maxRssBytes);}
 const userSeconds=complete.reduce((n,r)=>n+r.darwinTime.userSeconds,0),systemSeconds=complete.reduce((n,r)=>n+r.darwinTime.systemSeconds,0);
 return{perSlotMaxRssBytes,sumSlotMaximaUpperBoundBytes:Object.values(perSlotMaxRssBytes).reduce((n,value)=>n+value,0),commands:complete.length,allCommandsAccounted:complete.length===records.length,userSeconds,systemSeconds,leanCpuCoreEquivalents:wallMs>0?(userSeconds+systemSeconds)/(wallMs/1000):null,sumReportedMaxRssBytes:complete.reduce((n,r)=>n+r.darwinTime.maxRssBytes,0),maxCommandRssBytes:Math.max(0,...complete.map(r=>r.darwinTime.maxRssBytes)),aggregateBoundScope:'sum of per-command maxima is an upper bound for the timed Lean process set only; it is not an exact aggregate peak and excludes untimed drivers/Rust/browser processes'};
}
export function checkedPids(records){return new Set(records.flatMap(r=>[r.pid,r.timeWrapperPid].filter(Number.isInteger)));}
export function wrappedLeanRows(rows,records){
 const known=checkedPids(records),timeParents=new Set(records.map(r=>r.timeWrapperPid).filter(Number.isInteger));
 return rows.filter(row=>/(?:^|\/)lean$/.test(row.command)&&!known.has(row.pid)&&!timeParents.has(row.ppid));
}
