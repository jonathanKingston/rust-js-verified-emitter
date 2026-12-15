// Shared by Node and Chromium. Check both argument orders and both
// outcomes even when the branch does not return the payload.
export function checkChoices(signed, text) {
  const counts = {valid:0,invalid:0};
  function correct(actual, value, some) {
    if (!some ? actual!==null : !actual || Object.getPrototypeOf(actual)!==Object.prototype ||
        Reflect.ownKeys(actual).length!==1 || !Object.hasOwn(actual,'value') ||
        !Object.is(actual.value,value)) throw Error('wrong Option result');
    counts.valid++;
  }
  function fails(call, kind, msg) {
    try { call(); }
    catch (e) {
      if (e instanceof kind && e.message===msg) { counts.invalid++; return; }
      throw e;
    }
    throw Error('invalid argument was accepted');
  }
  for (const n of [-2147483648,-1,0,1,2147483647]) {
    correct(signed.always(n),n,true);
    for(const b of [false,true])correct(signed.to_i(n,b),n,b);
  }
  for(const s of ['','\0','a\0b','e\u0301','é','東','𝄞','\u{10ffff}']) {
    for(const b of [false,true]) {
      correct(text.present(s,b),s,b);
      correct(text.reversed(b,s),s,!b);
    }
  }
  const trap = {valueOf(){throw Error('coerced')},toString(){throw Error('coerced')}};
  for(const n of [-2147483649,2147483648,-0,NaN,Infinity,0.5,'1',false,null,1n,trap]) {
    fails(()=>signed.to_i(n,false),RangeError,'Expected a Rust i32');
    fails(()=>signed.always(n),RangeError,'Expected a Rust i32');
  }
  for(const s of ['\ud800','\udfff','a\ud800b',null,undefined,0,1n,true,trap]){
    fails(()=>text.present(s,false),TypeError,'Invalid Rust value');
    fails(()=>text.reversed(true,s),TypeError,'Invalid Rust value');
  }
  for (const flag of [0,null,'false',1n,trap]) {
    fails(()=>signed.to_i(1,flag),TypeError,'Expected a Rust bool');
    fails(()=>text.present('',flag),TypeError,'Expected a Rust bool');
    fails(()=>text.reversed(flag,trap),TypeError,'Expected a Rust bool');
  }
  fails(()=>signed.to_i(-0,0),RangeError,'Expected a Rust i32');
  fails(()=>text.present(trap,0),TypeError,'Invalid Rust value');
  const first=signed.always(4);
  first.value=2;
  correct(signed.always(4),4,true);
  return counts;
}

// The String is validated at entry. The source match observes only the tag.
export function checkTextPresence({absent}) {
  if (absent(null)!==true) throw Error('None was treated as present');
  for (const value of ['', 'é🦀\0', 'a'.repeat(64)])
    if (absent({value})!==false) throw Error('Some was treated as absent');

  let invalid=0;
  for (const v of [undefined,0,[],Object.assign([],{value:'text'}),{},Object.create({value:'text'}),
    {value:new String('x')},{value:false},{value:'\ud800'}]) {
    try { absent(v); }
    catch (e) {
      if (e.constructor===TypeError && e.message==='Invalid Rust value') { invalid++; continue; }
      throw e;
    }
    throw Error('malformed optional text accepted');
  }

  for (const fail of [0,1,2]) {
    const log=[], marker={};
    const record=key=>{log.push(key);if (log.length===fail) throw marker;};
    const input=new Proxy({get value(){record('read');return 'é';}},
      {getOwnPropertyDescriptor(target,key){record('own '+String(key));return Reflect.getOwnPropertyDescriptor(target,key);}});
    try {
      if (absent(input)!==false || fail) throw Error('unexpected optional text return');
    } catch (error) {
      if (!fail || error!==marker) throw error;
    }
    if (log.join(',')!==(fail===1?'own value':'own value,read')) throw Error('changed optional text observations');
  }
  return {valid:4,invalid,histories:3};
}
