// Shared Node/Chromium conformance assertions; these are test adapters.
export const loopNames=['rotate','captured','flip','classify','calls','guarded','nested'];
export function loopArguments([id,n,a,b]){
 if(id===0||id===6)return [n,a,b];
 if(id===2)return [n,Boolean(a)];
 return [n,a];
}
export function checkAeneasLoops(m,requests,expected){
 if(JSON.stringify(Object.keys(m).sort())!==JSON.stringify([...loopNames].sort()))throw Error('public exports');
 requests.forEach((row,i)=>{const [id]=row;
  let actual;try{const value=m[loopNames[id]](...loopArguments(row));actual=value===undefined?'unit':String(value)}catch(error){
   if(error.constructor!==Error||error.message!=='Rust panic')throw error;actual='panic';
  }
  if(actual!==expected[i])throw Error(`loop ${i}: ${actual} != ${expected[i]}`);
 });
 if(m.rotate(100000,7,9)!==7||m.rotate(100001,7,9)!==9)throw Error('stack-safe source loop');
 if(!Object.is(m.rotate(-0,-0,9),-0)||!Object.is(m.rotate(1,9,-0),-0))throw Error('signed zero');
 let coercions=0;const hostile={valueOf(){coercions++;return 1}};
 for(const bad of [NaN,Infinity,-1,0.5,4294967296,1n,'1',true,null,undefined,{},[],hostile]){
  const reject=args=>{let error;try{m.rotate(...args)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('boundary')};
  for(let slot=0;slot<3;slot++){const args=[0,7,9];args[slot]=bad;reject(args)}
  for(const name of ['captured','classify','calls','guarded']){let error;try{m[name](0,bad)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('unused input boundary')}
  let error;try{m.flip(bad,false)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('Boolean loop counter boundary');
  for(let slot=0;slot<3;slot++){const args=[0,0,0];args[slot]=bad;let error;try{m.nested(...args)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('nested boundary')}

 }
 for(const bad of [NaN,Infinity,-1,0,1,1n,'false',null,undefined,{},[],hostile]){let error;try{m.flip(0,bad)}catch(e){error=e}if(!(error instanceof TypeError))throw Error('Boolean admission')}
 if(coercions!==0)throw Error('input coercion');
}
// These two functions come from explicitly handwritten Lean source, not Rust.
export function checkSyntheticPredicates(m){
 for(const a of [false,true])for(const b of [false,true]){
  for(const [name,expected] of [['predicate',a||b?(a&&b?2:1):'panic'],['proposition',a&&b?undefined:'panic']]){
   let value,error;try{value=m[name](a,b)}catch(e){error=e}
   if(expected==='panic'){if(error?.constructor!==Error||error.message!=='Rust panic')throw Error('synthetic predicate panic')}
   else if(error||value!==expected)throw Error('synthetic predicate result');
  }
 }
}
