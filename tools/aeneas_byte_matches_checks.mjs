// Correctness observations only. Native, Core and JS are compared independently.
export const names=['boundary','grouped','local','returning','looping'];
export const requests=[];
for(let byte=0;byte<256;byte++){
 for(const name of names.slice(0,4))requests.push([name,[byte]]);
 for(const count of[0,1,2,7])requests.push(['looping',[byte,count]]);
}
for(const word of[256,511,512,65535,65536,4294967295])requests.push(['local',[word]]);
export function checkBoundary(module,assert){
 let coercions=0;const hostile={[Symbol.toPrimitive](){coercions++;throw Error('coercion')},valueOf(){coercions++;throw Error('coercion')}};
 for(const name of['boundary','grouped','returning','looping'])for(const bad of[-1,256,0.5,NaN,Infinity,1n,'0',null,undefined,hostile])assert.throws(()=>module[name](bad,0),RangeError);
 for(const bad of[-1,4294967296,0.5,NaN,Infinity,1n,'0',null,undefined,hostile]){assert.throws(()=>module.local(bad),RangeError);assert.throws(()=>module.looping(0,bad),RangeError);}
 assert.equal(coercions,0);assert(Object.is(module.grouped(-0),-0));assert.equal(module.boundary(-0),7);assert.equal(module.returning(-0),255);assert.equal(module.local(-0),2);
 assert.deepEqual(Object.keys(module).sort(),[...names].sort());
}
