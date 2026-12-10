// Shared Node/Chromium conformance assertions; these are test adapters.
export const loopNames=['rotate','captured','flip','classify','calls','guarded','nested','record','snapshot','multi','complex'];
export function loopArguments([id,n,a,b]){
 if(id===0||id===6||id===9||id===10)return [n,a,b];
 if(id===2)return [n,Boolean(a)];
 return [n,a];
}
// Complete cohort: 240 existing cases plus 160 record/product cases, 400 total.
export function loopRequests(){
 const requests=[];
for(const n of [0,1,2,3,16])for(const a of [0,1,4294967294,4294967295]){
 for(const b of [0,9,4294967295])requests.push([0,n,a,b]);
 requests.push([1,n,a,0]);
}
for(const n of [0,1,2,3,16]){
 for(const flag of [0,1])requests.push([2,n,flag,0]);
 for(const a of [0,1,2,7,4294967294,4294967295])for(const id of [3,4,5])requests.push([id,n,a,0]);
 for(const repeats of [0,1,3])for(const value of [0,1,4294967294,4294967295])requests.push([6,n,repeats,value]);
}
for(const n of [0,1,2,3,16])for(const a of [0,1,4294967294,4294967295]){
 for(const id of [7,8])requests.push([id,n,a,0]);
 for(const b of [0,9,4294967295])for(const id of [9,10])requests.push([id,n,a,b]);
}
 return requests;
}
// Canonicalize nested snapshots without hiding nested keys or relying on JSON
// object insertion order shared between native Rust and either JS emitter.
function stable(value){
 if(Array.isArray(value))return value.map(stable);
 if(value&&typeof value==='object')return Object.fromEntries(Object.entries(value).sort(([a],[b])=>a.localeCompare(b)).map(([key,field])=>[key,stable(field)]));
 return value;
}
export function normalizeLoopRow(row){return row.startsWith('{')?JSON.stringify(stable(JSON.parse(row))):row}
function observe(value){return value===undefined?'unit':value&&typeof value==='object'?JSON.stringify(stable(value)):String(value)}
export function checkAeneasLoops(m,requests,expected){
 if(JSON.stringify(Object.keys(m).sort())!==JSON.stringify([...loopNames].sort()))throw Error('public exports');
 requests.forEach((row,i)=>{const [id]=row;
  let actual;try{const value=m[loopNames[id]](...loopArguments(row));actual=observe(value)}catch(error){
   if(error.constructor!==Error||error.message!=='Rust panic')throw error;actual='panic';
  }
  if(actual!==expected[i])throw Error(`loop ${i}: ${actual} != ${expected[i]}`);
 });
 if(m.rotate(100000,7,9)!==7||m.rotate(100001,7,9)!==9)throw Error('stack-safe source loop');
 if(!Object.is(m.rotate(-0,-0,9),-0)||!Object.is(m.rotate(1,9,-0),-0))throw Error('signed zero');
 if(!Object.is(m.record(0,-0).value,-0)||!Object.is(m.multi(0,-0,9).before.value,-0))throw Error('aggregate signed zero');
 const first=m.snapshot(0,7),second=m.snapshot(0,7);
 if(first.before===first.after||first.before===second.before)throw Error('snapshot identity');
 first.before.value=99;first.after.enabled=true;
 if(first.after.value!==7||second.before.value!==7||second.after.enabled!==false)throw Error('snapshot isolation');
 let coercions=0;const hostile={valueOf(){coercions++;return 1}};
 for(const bad of [NaN,Infinity,-1,0.5,4294967296,1n,'1',true,null,undefined,{},[],hostile]){
  const reject=args=>{let error;try{m.rotate(...args)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('boundary')};
  for(let slot=0;slot<3;slot++){const args=[0,7,9];args[slot]=bad;reject(args)}
  for(const name of ['captured','classify','calls','guarded','record','snapshot']){let error;try{m[name](0,bad)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('unused input boundary')}
  let error;try{m.flip(bad,false)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('Boolean loop counter boundary');
  for(let slot=0;slot<3;slot++){const args=[0,0,0];args[slot]=bad;for(const name of ['nested','multi','complex']){let error;try{m[name](...args)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('nested/aggregate boundary')}}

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
