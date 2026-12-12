import assert from "node:assert/strict";
import { mkdtemp, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

let source = "";
for await (const chunk of process.stdin) source += chunk;
const dir = await mkdtemp(join(tmpdir(), "event-registration-"));
try {
  const url = pathToFileURL(join(dir, "app.mjs"));
  await writeFile(url, source);
  await writeFile(new URL("./events.mjs", url), "export const register = f => globalThis.bindEvent(f);");
  const module = await import(url);
  assert.deepEqual(Object.keys(module), ["create"]);
  const handlers = [];
  globalThis.bindEvent = f => ({raw: handlers.push(f)});
  const a = module.create(), b = module.create();
  assert.deepEqual(a, {last:3});
  assert.deepEqual(b, {last:6});
  assert.equal(handlers[0], handlers[1]);
  assert.equal(handlers[0], handlers[3]);
  assert.notEqual(handlers[1], handlers[2]);
  let reads = 0;
  handlers[0](b,{get raw(){reads++;return 4294967295;}});
  assert.equal(reads, 1);
  assert.equal(b.last,4294967295);
  assert.equal(a.last,3);
  const error = new Error("live");
  const throws = () => {throw error;};
  const identical = e => e === error;
  const trace = [];
  const event = {get raw(){trace.push("event");return 8;}};
  const state = {get last(){trace.push("state");return 4;},
    set last(value){assert.equal(this,state);trace.push(value);}};
  handlers[0](state,event);
  handlers[2](state,event);
  assert.deepEqual(trace,Array(2).fill(["state","state","state","event",8]).flat());
  trace.length=0;
  for(const invalid of [null, [], {}, Object.create({last:1}), {last:"1"}, {last:-1},
      {last:2**32}, {last:0.5}, {set last(x){throws();}}]) {
    assert.throws(()=>handlers[0](invalid,event), TypeError);
  }
  for (const [bad, count] of [[["a"],1],[[2,-1],2],[[2,3,2**32],3]]) {
    let i=0;
    assert.throws(()=>handlers[0]({get last(){return bad[i++];}},event), TypeError);
    assert.equal(i,count);
  }
  for(const fail of [1,2,3]){
    let reads=0;
    assert.throws(()=>handlers[0]({get last(){if(++reads===fail) throws();return 5;}},event), identical);
    assert.equal(reads,fail);
  }
  assert.deepEqual(trace,[]);
  assert.throws(()=>handlers[0]({get last(){return 0;}, set last(x){throws();}}, {raw:1}), identical);
  assert.throws(()=>handlers[0](a, {get raw(){throws();}}), identical);
  for (const bad of [null, [], {}, {raw:1, other:0}, {raw:"1"}, {raw:-1}, {raw:2**32}, {raw:1.5}]) {
    const expected = bad && Object.hasOwn(bad, 'raw') && Object.keys(bad).length === 1 ? RangeError : TypeError;
    assert.throws(()=>handlers[0](a,bad), expected);
    let calls = 0;
    globalThis.bindEvent = () => {calls++;return bad;};
    assert.throws(()=>module.create(),expected);
    assert.equal(calls,1);
  }
  assert.equal(a.last,3);
  globalThis.bindEvent = throws;
  assert.throws(()=>module.create(),identical);
  globalThis.bindEvent = () => ({get raw(){throws();}});
  assert.throws(()=>module.create(),identical);
} finally {
  await rm(dir, {recursive:true,force:true});
}
