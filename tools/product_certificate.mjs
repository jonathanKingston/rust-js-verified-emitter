// Test-only wrong-decoder control. Mutate one decoder definition and remove
// only its two laws and dependent source claim for the byte-positive control.
import assert from 'node:assert/strict';
function one(text,pattern,label){
 const matches=[...text.matchAll(pattern)];assert.equal(matches.length,1,label);
 return matches[0];
}
export function forgeProductDecoder(certificate,json,name){
 assert(typeof name==='string'&&name.length>0,'Missing selected decoder source');
 const document=JSON.parse(json);
 assert(Array.isArray(document.functions),'Missing functions');
 const selected=document.functions.map((f,index)=>({f,index})).filter(row=>row.f.name===name);
 assert.equal(selected.length,1,'Selected decoder source missing or ambiguous');
 const {f,index}=selected[0],record=f.result?.record;
 assert(Number.isSafeInteger(record)&&record>=0,'Selected loop requires a record result');
 const decoder='loopDecode'+index;
 const definition=one(certificate,new RegExp('^def '+decoder+' :[\\s\\S]*?(?=^theorem '+decoder+'_roundtrip\\b)','gm'),'Selected decoder definition missing or ambiguous');
 const from='Value.record '+record+' [',to='Value.record '+(record===0?1:0)+' [';
 assert.equal(definition[0].split(from).length,2,'Selected decoder tag missing or ambiguous');
 const changed=definition[0].replace(from,to);
 const forged=certificate.slice(0,definition.index)+changed+certificate.slice(definition.index+definition[0].length);
 assert.notEqual(forged,certificate,'Decoder mutation is unchanged');
 return {certificate:forged,program:index,decoder,record,json};
}
export function withoutSelectedDecoderClaims(mutation){
 const {certificate,program:index,decoder}=mutation;
 assert(Number.isSafeInteger(index)&&index>=0&&decoder==='loopDecode'+index,'Invalid selected decoder');
 const laws=one(certificate,new RegExp('^theorem '+decoder+'_roundtrip\\b[\\s\\S]*?(?=^theorem loopStep_eq'+index+'\\b)','gm'),'Selected decoder laws missing or ambiguous');
 assert.deepEqual([...laws[0].matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[decoder+'_roundtrip',decoder+'_sound'],'Unexpected theorem in selected decoder law block');
 const source=one(certificate,new RegExp('^theorem source_eq'+index+'\\b[\\s\\S]*?^#print axioms source_eq'+index+'\\n','gm'),'Selected decoder source claim missing or ambiguous');
 assert.equal([...source[0].matchAll(/^theorem /gm)].length,1,'Unexpected theorem inside selected source claim');
 assert(laws.index+laws[0].length<=source.index,'Overlapping decoder/source claim blocks');
 return certificate.slice(0,laws.index)+certificate.slice(laws.index+laws[0].length,source.index)+certificate.slice(source.index+source[0].length);
}
