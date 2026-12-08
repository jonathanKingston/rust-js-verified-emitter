import { strict as assert } from 'node:assert';
import { pathToFileURL } from 'node:url';
import { execFileSync } from 'node:child_process';
const [legacyPath, corePath, native] = process.argv.slice(2);
const legacy=await import(pathToFileURL(legacyPath));
const core=await import(pathToFileURL(corePath));
assert.deepEqual(Object.keys(core),Object.keys(legacy));
for (const line of execFileSync(native,{encoding:'utf8'}).trim().split('\n')) {
  const [count,up,expected,mutated]=line.split(' ');
  assert.equal(core.update(+count,up==='true'),+expected);
  assert.equal(core.update_mut(+count,up==='true'),+mutated);
}
let seed=0x12345678;
for(let i=0;i<4000;i++) {
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  for(const up of [false,true]) for(const name of ['update','update_mut'])
    assert.equal(core[name](seed,up),legacy[name](seed,up));
}
for(const n of [0,-0,1,9,10,11,2147483648,4294967295]) for(const up of [false,true]) for(const name of ['update','update_mut'])
  assert.ok(Object.is(core[name](n,up),legacy[name](n,up)));
for(const name of ['update','update_mut']) {
  for(const n of [-1,1.5,2**32,NaN,Infinity,1n,'4',{},null,undefined]) assert.throws(()=>core[name](n,true),RangeError);
  for(const b of [0,1,'true',{},null,undefined]) assert.throws(()=>core[name](1,b),TypeError);
}
let hooks=0;const hostile={valueOf(){hooks++;return 1},[Symbol.toPrimitive](){hooks++;return 1}};
assert.throws(()=>core.update(hostile,true),RangeError);assert.equal(hooks,0);
console.log('Core/Oxc counter parity passed native, 16000 seeded export observations, signed-zero and admission checks.');
