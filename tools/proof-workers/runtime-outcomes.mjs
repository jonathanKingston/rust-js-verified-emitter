// Exact pinned admission lines, not a general exception/nonzero allowance.
import {basename}from'node:path';import{readFileSync}from'node:fs';import{createHash}from'node:crypto';
import{resourceDiagnostic,infrastructureDiagnostic,fatalToolDiagnostic}from'./diagnostic-patterns.mjs';
export{fatalToolDiagnostic}from'./diagnostic-patterns.mjs';
function batchRequest(record,path){try{
 const input=record.inputHashes?.find(input=>input.path===path);
 if(record.inputHashes&&!input)return undefined;
 const bytes=readFileSync(input?.blob??path);if(input&&createHash('sha256').update(bytes).digest('hex')!==input.sha256)return undefined;
 return JSON.parse(bytes);
}catch{return undefined;}}
const nominalMessages=new Set(['unknown nominal source type ID','nominal metadata crate/preset mismatch','duplicate nominal metadata type','nominal metadata module/name mismatch','unsupported or erased nominal functional type: EmptySource.Empty','nominal metadata Rust path mismatch','nominal metadata version mismatch']);
export function classifyAdmissionLine(record,line){
 if(record.identity?.role!=='runtime')return null;
 const argv=record.argv,at=argv.indexOf('--run');if(at<0)return null;
 const entry=basename(argv[at+1]??''),args=argv.slice(at+2),namespace=record.identity.namespace;
 if(/^Validate(?:Core|Aeneas)?CounterMain\.lean$/.test(entry)&&/(?:^|\/)test_(?:core_counter_validation|aeneas_counter_validation|validation)\.py$/.test(namespace)&&line==='Counter translation validation rejected the JavaScript module.')return'admission/counter-translation';
 if(!['RunAeneasScalar.lean','ExportAeneasScalar.lean'].includes(entry)||!line.startsWith('uncaught exception: '))return null;
 const body=line.slice('uncaught exception: '.length);if(/uncaught exception:/i.test(body))return null;
 if(namespace.endsWith('exporter_reuse.mjs')&&args[0]==='--batch'){
  const input=batchRequest(record,args[2]);
  if(input===null&&body==="expected JSON array, got 'null'")return'admission/batch-json-array';
  if(body==='batch requires 1..256 requests for one source module'&&Array.isArray(input)&&(input.length===0||input.length>256||input.some(row=>Array.isArray(row)&&row[0]!==args[1])))return'admission/batch-shape-or-module';
  return null;
 }
 const selected=args[1]??'';
 if(namespace.endsWith('verify_compilation_unit.py')){
  if(selected==='Refusal.bound'&&body==='unsupported functional operation/effect: #0 % 2#u32')return'admission/unsupported-operation';
  if(selected==='Refusal.wide'&&body==='unsupported or erased nominal functional type: Aeneas.Std.U64')return'admission/unsupported-width';
  if(selected==='Refusal.paired'&&body==='unsupported scalar matcher shape')return'admission/unsupported-matcher';
  if(selected==='Fixture.missing'&&body==='Unknown constant `Fixture.missing`')return'admission/missing-declaration';
  if(selected==='externalCaller'&&body==='callee is outside selected source module: SharedCalls.subtract')return'admission/foreign-callee';
 }
 if(namespace.endsWith('aeneas_unsigned.mjs')){
  if(selected==='UnsignedSource.unsupported_add'&&body==='checked arithmetic is currently limited to u32')return'admission/unsigned-unsupported-arithmetic';
  const type=selected==='UnsignedSource.unsupported_usize'?'Aeneas.Std.Usize':selected==='UnsignedSource.unsupported_signed'?'Aeneas.Std.I32':null;
  if(type&&['unsupported functional type: '+type,'unsupported or erased nominal functional type: '+type].includes(body))return'admission/unsigned-unsupported-type';
 }
 if(namespace.endsWith('aeneas_records.mjs')){
  if(selected==='RecordSource.empty'&&body==='unsupported or erased nominal functional type: RecordSource.Empty')return'admission/erased-record';
  if(selected==='foreignRecord'&&body==='record is outside selected source module')return'admission/foreign-record';
 }
 if(namespace.endsWith('empty_records.mjs')&&selected==='EmptySource.empty'&&args.some(arg=>/bad-meta-(?:[0-9]|1[01])\.json$/.test(arg))&&nominalMessages.has(body))return'admission/nominal-metadata';
 if(namespace.endsWith('aeneas_loop_export.mjs')&&selected==='LoopProof.record_loop'&&body==='public product signatures are outside current admission')return'admission/public-product';
 return null;
}
export function classifyFailure(record,diagnostic,sawCheckingError){
 if(resourceDiagnostic.test(diagnostic)||infrastructureDiagnostic.test(diagnostic)||fatalToolDiagnostic.test(diagnostic))return null;
 const lines=diagnostic.split(/\r?\n/).filter(line=>line.length),uncaught=/uncaught exception:/i.test(diagnostic);
 if(record.status===0)return uncaught||lines.some(line=>classifyAdmissionLine(record,line))?null:'success';
 // Synthetic status1 may classify a pending line; only actual final1 admits a
 // completed negative. Exit2/124/125 are never checking/admission success.
 if(record.status!==1)return null;
 if(record.identity?.role!=='runtime')return!uncaught&&sawCheckingError?'kernel/checking-rejection':null;
 if(lines.length!==1)return null;
 return classifyAdmissionLine(record,lines[0]);
}
