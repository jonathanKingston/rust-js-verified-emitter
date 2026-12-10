// Narrow format-aware path metadata edits. Program terms/literals and all JS,
// Rust, text/include bytes remain raw. Every allowed edit is recorded verbatim.
import {canonical} from './paths.mjs';
import {scanLean,literalIncludes} from './lean-inputs.mjs';
function apply(text,edits){let result=text;for(const edit of [...edits].sort((a,b)=>b.start-a.start))result=result.slice(0,edit.start)+edit.after+result.slice(edit.end);return result;}
export function jsonSpans(text){
 const spans=new Map();let i=0;
 const ws=()=>{while(/\s/.test(text[i]??'')&&i<text.length)i++;};
 const string=()=>{const start=i++;while(i<text.length){if(text[i]==='\\'){i+=2;continue;}if(text[i++]==='"')break;}return{start,end:i,value:JSON.parse(text.slice(start,i))};};
 const escape=value=>value.replaceAll('~','~0').replaceAll('/','~1');
 function value(pointer){ws();if(text[i]==='"'){const span=string();spans.set(pointer,span);return;}
  if(text[i]==='{'){i++;ws();const keys=new Set();if(text[i]==='}'){i++;return;}while(true){ws();const key=string().value;if(keys.has(key))throw Error('Duplicate JSON metadata keys');keys.add(key);ws();if(text[i++]!==':')throw Error('Invalid JSON object');value(pointer+'/'+escape(key));ws();if(text[i++]==='}')break;}return;}
  if(text[i]==='['){i++;ws();if(text[i]===']'){i++;return;}let index=0;while(true){value(pointer+'/'+index++);ws();if(text[i++]===']')break;}return;}
  const start=i;while(i<text.length&&!/[\s,\]}]/.test(text[i]))i++;spans.set(pointer,{start,end:i,value:JSON.parse(text.slice(start,i))});
 }
 JSON.parse(text);value('');return spans;
}
export function normalizeInput(path,bytes,prefixes,{role='raw'}={}){
 const text=bytes.toString('utf8'),edits=[];if(role==='include-payload'||role==='opaque-data')return{bytes,edits};if(!Buffer.from(text,'utf8').equals(bytes))return{bytes,edits};
 if(path.endsWith('.lean')){
  const scan=scanLean(text);
  for(const comment of scan.comments)for(const match of text.slice(comment.start,comment.end).matchAll(/Source:\s*'([^'\r\n]*)'/g)){
   const before=match[1],after=canonical(before,prefixes);if(before!==after){const start=comment.start+match.index+match[0].indexOf("'")+1;edits.push({start,end:start+before.length,before,after,kind:'Lean Source provenance comment'});}
  }
  for(const token of literalIncludes(text)){
   const after=canonical(token.value,prefixes);if(after===token.value)continue;
   if(!token.raw&&JSON.stringify(token.value)!==token.literal)throw Error('Unsupported encoded include_str path');
   const before=text.slice(token.contentStart,token.contentEnd),encoded=token.raw?after:JSON.stringify(after).slice(1,-1);
   edits.push({start:token.contentStart,end:token.contentEnd,before,after:encoded,kind:'actual include_str literal filepath'});
  }
 }else if(path.endsWith('.llbc')||role==='exporter-batch'){
  let data,spans;try{data=JSON.parse(text);spans=jsonSpans(text);}catch{return{bytes,edits};}
  const pointers=[];
  if(path.endsWith('.llbc')&&typeof data?.charon_version==='string'&&Array.isArray(data?.translated?.files))for(let i=0;i<data.translated.files.length;i++)if(typeof data.translated.files[i]?.name?.Local==='string')pointers.push(`/translated/files/${i}/name/Local`);
  if(role==='exporter-batch'&&Array.isArray(data))for(let i=0;i<data.length;i++){const row=data[i];if(Array.isArray(row)&&row.length>=5&&row.slice(0,5).every(value=>typeof value==='string'))for(const index of [2,3,4])pointers.push(`/${i}/${index}`);}
  for(const pointer of pointers){const span=spans.get(pointer);if(!span)continue;const after=canonical(span.value,prefixes);if(after===span.value)continue;const before=text.slice(span.start,span.end);if(before!==JSON.stringify(span.value))throw Error('Unsupported encoded JSON path metadata');edits.push({...span,before,after:JSON.stringify(after),kind:'allowlisted JSON filepath',pointer});}
 }
 return{bytes:Buffer.from(apply(text,edits),'utf8'),edits};
}

export {apply as applyMetadataEdits};
