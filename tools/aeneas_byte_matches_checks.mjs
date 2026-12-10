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

// Test-only semantic decoder forgery. Keep the byte pattern/binder well typed;
// decode every byte as zero in exactly one selected private resolver body.
export function wrongByteArgumentDecoder(certificate,name){
 if(typeof certificate!=='string'||typeof name!=='string'||!/^[_A-Za-z][_A-Za-z0-9.]*$/.test(name))throw Error('invalid decoder fixture');
 const rows=certificate.split('\n').filter(line=>line.startsWith('  | "'+name+'", '));
 if(rows.length!==1)throw Error('expected one selected resolver row');
 const row=rows[0],pattern='[(Value.byte p0)]',from='_root_.'+name+' p0';
 if(row.split(pattern).length!==2||row.split(from).length!==2||certificate.split(row).length!==2)throw Error('unexpected byte resolver fixture');
 const replacement=row.replace(from,'_root_.'+name+' (0#u8)');
 const result=certificate.replace(row,replacement);if(result===certificate)throw Error('unchanged decoder fixture');return result;
}
