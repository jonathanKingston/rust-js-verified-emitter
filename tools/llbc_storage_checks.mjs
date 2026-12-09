// Correctness assertions shared by Node and Chromium, never compiler templates.
export const names=['shared_then_mutate','methods','ordered_before','ordered_after','repeated'];
export function requests(){
 const seen=new Set(),rows=[];
 for(const name of names)for(const first of[0,1,7,9,2147483647,2147483648,4294967294,4294967295])for(const second of[0,4294967295])for(const amount of[0,1,2,4294967295])for(const enabled of[false,true]){
  const args=name==='methods'?[first,amount,enabled]:name.startsWith('ordered_')?[first,second,amount]:[first,enabled];
  const key=JSON.stringify([name,args]);if(seen.has(key))continue;seen.add(key);rows.push({name,args,native:[first,second,enabled,amount],cohort:"boundary"});
 }
 let seed=0x5a17c0de;const random=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
 for(const name of names)for(let i=0;i<32;i++){const first=random(),second=random(),enabled=Boolean(random()&1),amount=i%2?random():random()%16;const args=name==='methods'?[first,amount,enabled]:name.startsWith('ordered_')?[first,second,amount]:[first,enabled];const key=JSON.stringify([name,args]);if(seen.has(key))throw Error('seeded fixture collision');seen.add(key);rows.push({name,args,native:[first,second,enabled,amount],cohort:"seeded"});}
 return rows;
}
export function checkPublic(module,rows){
 const check=(ok,message)=>{if(!ok)throw Error(message);};
 check(JSON.stringify(Object.keys(module).sort())===JSON.stringify([...names].sort()),'exact public export surface');
 for(const {name,args,expected} of rows){let value,error;try{value=module[name](...args);}catch(e){error=e;}
  if(expected==='panic')check(error?.constructor===Error&&error.message==='Rust panic','exact Rust panic');
  else check(!error&&JSON.stringify(value)===JSON.stringify(expected),'source/native public observation');
 }
 const zero=module.shared_then_mutate(-0,true);check(Object.is(zero.before,-0)&&zero.after===1,'signed zero survives record read');
 const first=module.shared_then_mutate(7,true);first.before=99;first.enabled=false;check(module.shared_then_mutate(7,true).before===7,'returned values do not expose storage');
 let touched=0;const hostile={[Symbol.toPrimitive](){touched++;return 1;}};
 for(const bad of[hostile,undefined,null,true,'1',Symbol(),NaN,Infinity,-1,0.5,4294967296,1n]){
  let error;try{module.shared_then_mutate(bad,true);}catch(e){error=e;}check(error?.constructor===RangeError,'u32 rejection before private effects');
 }
 let error;try{module.shared_then_mutate(1,hostile);}catch(e){error=e;}check(error?.constructor===TypeError&&touched===0,'Boolean noncoercion');
}
