// Handbuilt Core private arrays, shared Node/Chromium diagnostics. No source or timings.
export function checkArrays(m, lane) {
  const check = (ok, label) => { if (!ok) throw Error(label); };
  const panic = action => {
    let error;
    try { action(); } catch (caught) { error = caught; }
    check(error?.constructor === Error && error.message === 'Rust panic', 'array bounds panic');
  };
  const wide = lane === 'usize64';
  const edge = lane === 'u8' ? 255 : wide ? 18446744073709551615n : 4294967295;
  check(Object.keys(m).sort().join(',') === 'empty_get,empty_length,empty_set,get,run', 'only declared exports');
  for (const index of [0, 1]) {
    const r = m.run(index, 7, edge);
    check(r.before === (index === 0 ? 7 : edge) && r.after === edge && r.newer === 7 && r.length === 2,
      'Copy and both SetCopy snapshots remain immutable');
    check(m.get(index, 7) === r.before, 'private Get');
  }
  const zero = m.run(-0, -0, -0);
  check(Object.is(zero.before, -0) && Object.is(zero.after, -0) && Object.is(zero.newer, -0) &&
    Object.is(m.get(-0, -0), -0), 'SameValue zero preserved');
  check(m.empty_length() === 0, 'empty static length');
  for (const index of [0, 1, 4294967295]) {
    panic(() => m.empty_get(index)); panic(() => m.empty_set(index, 0));
  }
  for (const index of [2, 4294967295]) { panic(() => m.get(index, 0)); panic(() => m.run(index, 0, 1)); }
  if (wide) {
    check(m.get(1n, 0) === edge, 'small BigInt public index normalization');
    const r = m.run(0n, 1n, 9007199254740993n);
    check(r.before === 1 && r.after === 9007199254740993n && r.newer === 1, 'canonical scalar representations');
    const RealNumber = Number;
    let conversions = 0;
    globalThis.Number = new Proxy(RealNumber, {apply(target, self, args) { conversions++; return Reflect.apply(target, self, args); }});
    try {
      for (const index of [9007199254740993n, 18446744073709551615n]) {
        panic(() => m.get(index, 0)); panic(() => m.run(index, 0, 1));
        panic(() => m.empty_get(index)); panic(() => m.empty_set(index, 0));
      }
      check(conversions === 0, 'full BigInt bounds precede Number conversion');
      check(m.get(1n, 0) === edge && conversions === 1, 'successful small public BigInt converts once');
    } finally { globalThis.Number = RealNumber; }
  }
  let touched = 0;
  const hostile = { [Symbol.toPrimitive]() { touched++; return 0; } };
  for (const bad of ['constructor', Symbol(), hostile, NaN, Infinity, -1, 0.5]) {
    let error;
    try { m.get(bad, 0); } catch (caught) { error = caught; }
    check(error?.constructor === RangeError, 'invalid public scalar refused');
  }
  check(touched === 0, 'no public coercion');
}
