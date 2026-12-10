// Handwritten validation shared by Node and browser; never compiler templates.
export const names=['boundary','grouped','local','returning','looping','byte_state'];
export function cases(){
 const rows=[];
 for(let value=0;value<256;value++)for(const name of names)for(const steps of(['looping','byte_state'].includes(name)?[0,1,3]:[null])){
  const args=[value,...(steps===null?[]:[steps])];let expected;
  if(name==='boundary'||name==='returning')expected=value===0?255:value===255?0:value;
  if(name==='grouped')expected=[0,1,255].includes(value)?10:20;
  if(name==='local')expected=(value===0?10:value===255?20:30)+(value===3?1:0);
  if(name==='looping')expected=steps*(value===0?1:value===255?2:3);
  if(name==='byte_state'){expected=value;for(let n=0;n<steps;n++)expected=[0,255].includes(expected)?1:0;}
  rows.push({name,args,expected});
 }
 return rows;
}
export const bridgeCases=()=>Array.from({length:256},(_,n)=>({name:'bridge',args:[n],expected:n===0?255:n===255?0:n}));
export function checkRows(module,rows,control){
 for(const row of rows){if(module[row.name](...row.args)!==row.expected)throw Error('source mismatch '+JSON.stringify(row));if(control&&(control[row.name](...row.args)>>>0)!==row.expected)throw Error('Rust Wasm mismatch '+JSON.stringify(row));}
}
export function checkBoundary(module){
 let touched=0;const hostile={[Symbol.toPrimitive](){touched++;return 1;}};
 for(const name of names)for(const value of [hostile,'1',1n,undefined,null,true,NaN,Infinity,-1,256,0.5]){
  let error;try{module[name](value,1);}catch(caught){error=caught;}if(error?.constructor!==RangeError)throw Error('expected u8 RangeError '+name);
 }
 for(const name of ['looping','byte_state'])for(const value of [hostile,'1',1n,undefined,null,true,NaN,Infinity,-1,2**32,0.5]){
  let error;try{module[name](1,value);}catch(caught){error=caught;}if(error?.constructor!==RangeError)throw Error('expected u32 step RangeError '+name);
 }
 if(touched!==0||module.boundary(-0)!==255||module.returning(-0)!==255)throw Error('byte boundary coerced or changed zero matching');
}
