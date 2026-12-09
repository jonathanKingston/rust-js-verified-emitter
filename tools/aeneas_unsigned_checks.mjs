// Controls for actual extracted fixed-width source modules; no performance timing.
const byteEdges=[0,1,127,128,254,255];
const words=[0,1,254,255,256,257,65535,65536,0x7fffffff,0x80000000,0xffffffff];
let seed=0x4a7119;
for(let i=0;i<100;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;words.push(seed);}
export const names=['byte_identity','byte_constant','widen','narrow','byte_equal','byte_different','byte_less','byte_less_equal','byte_greater','byte_greater_equal','call_narrow','snapshot'];
export const requests=[];
for(const x of byteEdges)requests.push(['byte_identity',[x]],['snapshot',[x]]);
requests.push(['byte_constant',[]]);
for(let x=0;x<256;x++)requests.push(['widen',[x]]);
for(const x of words)requests.push(['narrow',[x]],['call_narrow',[x]]);
for(const name of names.filter(n=>n.startsWith('byte_')&&!['byte_identity','byte_constant'].includes(n)))for(const a of byteEdges)for(const b of byteEdges)requests.push([name,[a,b]]);
export function checkBoundary(module,assert){
 const hostile={valueOf(){throw Error('coercion');},toString(){throw Error('coercion');}};
 for(const value of [-1,256,1.5,NaN,Infinity,1n,'1',null,undefined,hostile])assert.throws(()=>module.byte_identity(value),RangeError);
 for(const value of [-1,2**32,1.5,NaN,Infinity,1n,'1',null,undefined,hostile])assert.throws(()=>module.narrow(value),RangeError);
 assert(Object.is(module.byte_identity(-0),-0));
 assert(Object.is(module.widen(-0),-0));
 const saved=module.snapshot(7);assert.deepEqual(saved,{small:7,wide:7});assert.notEqual(saved,module.snapshot(7));
 saved.small=9;assert.deepEqual(module.snapshot(7),{small:7,wide:7});
 assert.equal(module.private_narrow,undefined);
}
