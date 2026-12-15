// This parser does not evaluate Lean or JavaScript. It returns only bounded plain text.
export const MAX_BYTES=256*1024;
const goal=s=>s.includes('⊢')||s.trim()==='no goals';
export function importTrace(text){
 if(typeof text!=='string'||new TextEncoder().encode(text).byteLength>MAX_BYTES)throw Error('Use a JSONL trace under 256 KiB.');
 const rows=text.split(/\r?\n/).filter(s=>s.trim());
 if(!rows.length||rows.length>1024)throw Error('This trace is empty or has too many messages.');
 const steps=[];
 for(const row of rows){
  let m;try{m=JSON.parse(row);}catch{throw Error('Expected newline-delimited Lean JSON.');}
  if(!m||typeof m!=='object'||Array.isArray(m)||typeof m.data!=='string'||typeof m.severity!=='string')throw Error('A message is missing Lean severity or text.');
  if(m.severity==='error')throw Error('This capture includes a Lean error. Fix the proof and capture it again.');
  if(m.severity!=="information"||!(goal(m.data)||(m.kind==="trace"&&m.data==="")))continue;
  const line=m.pos?.line;
  if((line!==undefined&&(!Number.isInteger(line)||line<1||line>1e7))||m.data.length>12000)throw Error('A proof state is too large or has an invalid source line.');
  if(steps.length>=200)throw Error('Use a trace with at most 200 proof states.');
  steps.push({line:line??null,state:m.data.trimEnd()});
 }
 if(!steps.length)throw Error('No goal states found. Add trace_state to your local proof.');
 return steps;
}


export function importSource(bytes) {
 if(!(bytes instanceof Uint8Array)||bytes.length>MAX_BYTES)throw Error('Use a .lean source file under 256 KiB.');
 let source;
 try{source=new TextDecoder('utf-8',{fatal:true}).decode(bytes);}catch{throw Error('This .lean file is not UTF-8 text.');}
 if(!source.trim()||source.includes('\0'))throw Error('This .lean file is empty or not plain text.');
 return source;
}
