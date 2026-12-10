// Handbuilt Core control-flow fixtures: these are not frontend extraction tests.
export function checkCycles(m) {
  const check=(ok,message)=>{if(!ok)throw Error(message)};
  const panic=f=>{let error;try{f()}catch(e){error=e}check(error?.constructor===Error&&error.message==='Rust panic','preserved panic')};
  check(m.settle(true)===false&&m.settle(false)===false,'nonentry conditional self-loop');
  for(const n of [0,1,2,3])for(const a of [0,1,2147483648,4294967295])for(const b of [0,1,2147483648,4294967295]) {
    const expected=BigInt(a)+BigInt(n)*BigInt(b);
    for(const name of ['accumulate','called']) {
      if(expected>4294967295n)panic(()=>m[name](n,a,b));
      else check(m[name](n,a,b)===Number(expected),'full-width checked arithmetic');
    }
  }
  for(const n of [0,1,2,3,16,33,100000]) {

    check(m.rotate(n,7,9)===(n%2===0?7:9),'simultaneous swap');
    for(const name of ['accumulate','called'])check(m[name](n,7,9)===7+n*9,name);
    check(m.ignored(n,7,9)===undefined,'unit loop');
    check(m.flag(n,7,9)===(n%2===0),'Boolean result');
    const r=m.snapshot(n,7,9);
    check(r.first===(n%2===0?7:9)&&r.second===(n%2===0?9:7),'record transfer');
    r.first=999;check(m.snapshot(n,7,9).first!==999,'fresh boundary');
  }
  for(const name of ['accumulate','called','ignored']) {
    panic(()=>m[name](1,4294967295,1));
    check(m[name](0,4294967295,1)===(name==='ignored'?undefined:4294967295),'unselected trap');
  }
  check(Object.is(m.rotate(0,-0,1),-0),'initial signed zero');
  check(Object.is(m.rotate(1,1,-0),-0),'carried signed zero');
  check(Object.is(m.snapshot(1,1,-0).first,-0),'record signed zero');
  let touched=0;const hostile={valueOf(){touched++;return 1}};
  for(const args of [[hostile,1,2],[1,hostile,2],[1,2,hostile],[1n,1,2],[1,NaN,2],[-1,1,2],[4294967296,1,2]]) {
    let error;try{m.rotate(...args)}catch(e){error=e}check(error instanceof RangeError,'boundary');
  }
  check(touched===0,'noncoercing boundary');
  check(m.rotate(0,7,9,hostile)===7&&touched===0,'extra arguments');
}
