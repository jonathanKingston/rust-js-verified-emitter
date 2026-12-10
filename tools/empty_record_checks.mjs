export const roots=['empty','other','unit','unit_alias','empty_alias','choose','sequence'];
const counts=[0,1,7,9,0x7fffffff,0x80000000,0xfffffffe,0xffffffff];
export const requests=[...roots.slice(0,5).map(n=>[n,[]]),...counts.flatMap(n=>[false,true].map(b=>['choose',[b,n]])),...counts.map(n=>['sequence',[n]])];
export function outcome(fn,args){
  try { const value=fn(...args);return value===undefined?'unit':value; }
  catch(error){if(error.constructor!==Error||error.message!=='Rust panic')throw error;return 'panic';}
}
export function checkEmpty(a,b){
 const assert=(ok,message)=>{if(!ok)throw Error(message)};
 assert(Object.keys(a).sort().join('|')===[...roots].sort().join('|'),'Private helper leaked');
 for(const [name,args]of requests)assert(JSON.stringify(outcome(a[name],args))===JSON.stringify(outcome(b[name],args)),`${name} mismatch`);
 assert(a.unit()===undefined&&a.unit_alias()===undefined,'Unit acquired record representation');
 for(const name of ['empty','other','empty_alias']){const x=a[name](),y=a[name]();assert(x&&typeof x==='object'&&Object.keys(x).length===0&&x!==y,'Empty factory representation/alias');}
 const x=a.choose(false,7);assert(x.empty!==x.other,'Nested zero records alias');x.empty.changed=true;assert(!('changed'in x.other),'Mutation crossed zero-record fields');
 assert(Object.is(a.choose(false,-0).value,b.choose(false,-0).value),'Signed zero mismatch');
 let error;try{a.choose(0,2**32)}catch(e){error=e}assert(error instanceof TypeError&&error.message==='Expected a Rust bool','Guard order');
}
