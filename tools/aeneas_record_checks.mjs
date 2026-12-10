// Shared functional browser/Node controls, not compiler runtime code.
export const requests = [0,1,7,9,0x7fffffff,0x80000000,0xfffffffe,0xffffffff]
  .flatMap(n => [false,true].flatMap(flag => [
    ['snapshot',[n,flag]], ['rewrite',[n,flag,false]], ['rewrite',[n,flag,true]],
  ]));
export function outcome(fn,args) {
  try { return fn(...args); }
  catch(error) {
    if(error.constructor !== Error || error.message !== 'Rust panic') throw error;
    return 'panic';
  }
}
export function checkRecords(aeneas, llbc) {
  const assert = (condition, message) => { if (!condition) throw new Error(message); };
  assert(Object.keys(aeneas).sort().join('|') === 'rewrite|snapshot', 'Private helper exported');
  for(const [name,args] of requests) {
    assert(JSON.stringify(outcome(aeneas[name],args)) === JSON.stringify(outcome(llbc[name],args)), `${name}: record mismatch`);
  }
  const snapshot = aeneas.snapshot(7,true);
  snapshot.before.count = 999;
  assert(snapshot.alias.count === 7 && snapshot.after.count === 8, 'Public nested alias leaked');
  for(const name of ['snapshot','rewrite']) {
    const a = aeneas[name](-0,true,false), b = llbc[name](-0,true,false);
    assert(Object.is(a.alias.count,b.alias.count), 'Signed zero mismatch');
    let hooks = 0, caught;
    const hostile = {valueOf(){hooks++;return 1}, [Symbol.toPrimitive](){hooks++;return 1}};
    try { aeneas[name](hostile,true,false); } catch(error) {caught=error;}
    assert(caught instanceof RangeError && caught.message === 'Expected a Rust u32' && hooks === 0, 'Input coercion');
  }
  let caught;
  try { aeneas.rewrite(0xffffffff,true,0); } catch(error) { caught=error; }
  assert(caught instanceof TypeError && caught.message === 'Expected a Rust bool', 'Guard order changed');
}
