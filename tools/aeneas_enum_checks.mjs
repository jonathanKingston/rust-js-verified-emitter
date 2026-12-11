// Completion accounting for generated enum observation facts, not a preservation proof.
import assert from 'node:assert/strict';
import {existsSync} from 'node:fs';
import {requireAeneasExporterRejection} from './lean_rejection.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
export function requireEnumCompletion(result,certificate,document,label='Enum source/bytes',mode='whole') {
 const json=typeof document==='string'?JSON.parse(document):document;
 requireClosedCompletion(result,certificate,label,json.functions.length,mode);
 assert(Array.isArray(json.enums)&&json.enums.length>0&&json.enums.length<=256,label+': enum layouts required');
 const expected=[];
 for(let id=0;id<json.enums.length;id++){
  const tags=json.enums[id].discriminants;
  assert(Array.isArray(tags)&&tags.length>0,label+': nonempty observations required');
  assert.equal(new Set(tags).size,tags.length,label+': duplicate observed tag');
  for(let index=0;index<tags.length;index++){
   assert(Number.isSafeInteger(tags[index])&&tags[index]>=0&&tags[index]<=0xffffffff,label+': U32 tag required');
   expected.push('enum_observe'+id+'_'+index);
  }
 }
 assert(expected.length<=256,label+': observation budget exceeded');
 const declared=[...certificate.matchAll(/^theorem (enum_observe\d+_\d+)\b/gm)].map(m=>m[1]);
 assert.deepEqual(declared,expected,label+': missing or extra observation facts');
 const lines=certificate.split('\n');
 for(const name of expected){
  const header=lines.findIndex(line=>line.startsWith('theorem '+name+' '));
  const next=lines.slice(header+1).find(line=>line.length>0&&!/^\s/.test(line));
  assert.equal(next,'#print axioms '+name,label+': observation print must be immediate');
 }
 const actual=[...result.stdout.matchAll(/^'AeneasCallsArtifact\.(enum_observe\d+_\d+)' (?:depends on axioms:|does not depend on any axioms)/gm)].map(m=>m[1]);
 assert.deepEqual(actual,expected,label+': incomplete/extra observation ledgers');
 return result.stdout+result.stderr;
}

// Explicit operational admission cases, separate from kernel false-claim controls.
export function requireEnumRefusal(label,reason,files,invoke) {
 assert.equal(files.length,2,'Enum refusal requires JSON and certificate paths');
 for(const file of files)assert(!existsSync(file),label+': output existed before refusal');
 const result=invoke();
 requireAeneasExporterRejection(result,label,{kind:'functional-enum',reason});
 for(const file of files)assert(!existsSync(file),label+': refused exporter wrote output');
 return result;
}

// Accounting for a certified conversion that maps each tested input to the
// fieldless constructor with that exact tag and returns Rust Err on a miss.
export function requireEnumResultConversion(fn, tags, layout = 0) {
  assert.deepEqual(fn.parameters, ['u32']);
  assert.deepEqual(fn.result, { enum_result: layout });
  let body = fn.body;
  for (const tag of tags) {
    assert.equal(body.length, 4);
    assert.deepEqual(body.slice(0, 3), [
      'branch', ['equal', ['param', 0], ['literal', tag]],
      ['ret', ['enum_result_ok', layout, ['enum_literal', layout, tag]]],
    ]);
    body = body[3];
  }
  assert.deepEqual(body, ['ret', ['enum_result_err', layout]]);
}
