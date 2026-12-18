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
