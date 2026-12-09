export function checkLoops(m, rows) {
  const names=['rotate','calls','initialized','nested','classify','ignored','record'];
  const arities=[3,2,1,2,2,2,2];
  if(JSON.stringify(Object.keys(m).sort())!==JSON.stringify([...names,'endless'].sort()))throw Error('exports');
  for(const {id,n,a,b,result} of rows) {
    const args=[n,a,b].slice(0,arities[id]);
    let value,error;try{value=m[names[id]](...args)}catch(e){error=e}
    if(result==='panic') {
      if(error?.constructor!==Error||error.message!=='Rust panic')throw Error(`panic ${id} ${args}`);
    } else {
      if(error)throw error;
      const canonical=value=>value&&typeof value==='object'?JSON.stringify(value,Object.keys(value).sort()):JSON.stringify(value);
      const actual=value===undefined?'unit':canonical(value);
      const expected=result==='unit'?result:canonical(JSON.parse(result));
      if(actual!==expected)throw Error(`result ${id} ${args}: ${actual} != ${result}`);
    }
  }
  for(const n of [100000,100001])if(m.rotate(n,7,9)!==(n%2===0?7:9))throw Error('stack-safe source loop');
  if(!Object.is(m.rotate(0,-0,1),-0)||!Object.is(m.rotate(1,1,-0),-0))throw Error('signed zero');
  const a=m.record(0,7),b=m.record(0,7);a.value=99;if(b.value!==7)throw Error('fresh records');
  let touched=0;const hostile={valueOf(){touched++;return 1}};
  for(const args of [[hostile,1,2],[1,hostile,2],[1,2,hostile],[1n,1,2],[1,NaN,2],[-1,1,2]]) {
    let error;try{m.rotate(...args)}catch(e){error=e}if(!(error instanceof RangeError))throw Error('boundary');
  }
  if(touched!==0)throw Error('coercion');
}
