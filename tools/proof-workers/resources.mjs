// Prototype sampling only. Sampled RSS peaks/CPU are lower bounds, not benchmarks.
import {execFileSync} from 'node:child_process';

export function cpuSeconds(text) {
  let days = 0;
  if (text.includes('-')) [days, text] = text.split('-');
  return Number(days) * 86400 + text.split(':').map(Number).reduce((n, part) => n * 60 + part, 0);
}
export function parseProcesses(text) {
  return text.trim().split('\n').filter(Boolean).map(line => {
    const [pid, ppid, rss, cpu, percent, ...command] = line.trim().split(/\s+/);
    return {pid: Number(pid), ppid: Number(ppid), rssKiB: Number(rss), cpuSeconds: cpuSeconds(cpu), lifetimeCpuPercent: Number(percent), command: command.join(' ')};
  });
}
export function ownedProcesses(rows, roots) {
  const owner = new Map([...roots].map(([id, pid]) => [pid, id]));
  let changed = true;
  while (changed) {
    changed = false;
    for (const row of rows) if (!owner.has(row.pid) && owner.has(row.ppid)) {
      owner.set(row.pid, owner.get(row.ppid)); changed = true;
    }
  }
  return rows.filter(row => owner.has(row.pid)).map(row => ({...row, task: owner.get(row.pid)}));
}
export function sampleProcessState(roots) {
  const all=parseProcesses(execFileSync('/bin/ps',['-axo','pid=,ppid=,rss=,time=,%cpu=,comm='],{encoding:'utf8',timeout:3000}));
  const owned=ownedProcesses(all,roots),pids=new Set(owned.map(p=>p.pid));
  return{owned,background:all.filter(p=>!pids.has(p.pid))};
}
export function sampleProcesses(roots){return sampleProcessState(roots).owned;}
export function selectBackground(rows){const byRss=[...rows].sort((a,b)=>b.rssKiB-a.rssKiB).slice(0,20),byCpu=[...rows].sort((a,b)=>b.lifetimeCpuPercent-a.lifetimeCpuPercent).slice(0,20);return [...new Map([...byRss,...byCpu].map(row=>[row.pid,row])).values()];}
export function hostPressure() {
  if (process.platform !== 'darwin') return {supported: false, platform: process.platform};
  const result = {};
  for (const [name, command, argv] of [
    ['vmStat', '/usr/bin/vm_stat', []],
    ['memoryPressure', '/usr/bin/memory_pressure', ['-Q']],
    ['swapUsage', '/usr/sbin/sysctl', ['vm.swapusage']],
  ]) {
    try { result[name] = {ok: true, raw: execFileSync(command, argv, {encoding: 'utf8', timeout: 3000})}; }
    catch (error) { result[name] = {ok: false, error: String(error)}; }
  }
  result.parsed=parsePressure(result);
  return result;
}

export function parsePressure(snapshot){
 const pressure=snapshot.memoryPressure?.raw?.match(/System-wide memory free percentage:\s*(\d+)%/i);
 const swap=snapshot.swapUsage?.raw?.match(/used\s*=\s*([\d.]+)([KMGT])?/i);
 const page=snapshot.vmStat?.raw?.match(/page size of (\d+) bytes/i),free=snapshot.vmStat?.raw?.match(/Pages free:\s*(\d+)/i);
 const multiplier={K:1024,M:1024**2,G:1024**3,T:1024**4};
 return{pressureFreeMetricPercent:pressure?Number(pressure[1]):null,swapUsedBytes:swap?Number(swap[1])*(multiplier[swap[2]?.toUpperCase()]??1):null,unallocatedFreePageBytes:page&&free?Number(page[1])*Number(free[1]):null,scope:'OS pressure percentage and unallocated free pages are distinct metrics; neither is inferred from summed RSS'};
}
export function summarizePressure(before,samples,after){
 const rows=[before,...samples,after].filter(Boolean).map(value=>value.parsed??parsePressure(value));
 const pressures=rows.map(r=>r.pressureFreeMetricPercent).filter(n=>n!==null),swaps=rows.map(r=>r.swapUsedBytes).filter(n=>n!==null);
 return{before:rows[0]??null,after:rows.at(-1)??null,minPressureFreeMetricPercent:pressures.length?Math.min(...pressures):null,maxSwapUsedBytes:swaps.length?Math.max(...swaps):null,swapUsedDeltaBytes:rows.length&&rows[0].swapUsedBytes!==null&&rows.at(-1).swapUsedBytes!==null?rows.at(-1).swapUsedBytes-rows[0].swapUsedBytes:null};
}
