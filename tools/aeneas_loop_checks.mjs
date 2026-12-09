// Shared Node/Chromium conformance assertions; these are test adapters.
export function checkAeneasLoops(m,requests,expected){
 if(JSON.stringify(Object.keys(m).sort())!==JSON.stringify(['captured','rotate']))throw Error('public exports');
 requests.forEach(([id,n,a,b],i)=>{
  let actual;try{const value=id===0?m.rotate(n,a,b):m.captured(n,a);actual=value===undefined?'unit':String(value)}catch(error){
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
  let error;try{m.captured(0,bad)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('unused input boundary');
 }
 if(coercions!==0)throw Error('input coercion');
}
