// Handbuilt Core diagnostics, shared by Node and Chromium. No Rust-source claim.
export function checkStorage(m, lane) {
  const check = (ok, label) => { if (!ok) throw Error(label); };
  const edge = lane === 'u8' ? 255 : lane === 'usize64' ? 18446744073709551615n : 4294967295;
  check(Object.keys(m).join(',') === 'run', 'only declared export');
  for (const [a, b] of [[0, 1], [13, 7], [edge, 0], [0, edge]]) {
    const r = m.run(a, b);
    check(r.before.value === a && r.after.value === b && r.observed === b,
      'snapshot isolation and live read-only alias');
    check(r.before !== r.after, 'distinct public snapshots');
    r.before.value = 42;
    check(r.after.value === b && m.run(a, b).before.value === a,
      'public mutation cannot reach storage or future calls');
  }
  const zero = m.run(-0, -0);
  check(Object.is(zero.before.value, -0) && Object.is(zero.after.value, -0) &&
    Object.is(zero.observed, -0), 'SameValue zero preservation');
  if (lane === 'usize64') {
    const r = m.run(1n, 9007199254740993n);
    check(r.before.value === 1 && r.after.value === 9007199254740993n &&
      r.observed === 9007199254740993n, 'canonical small Number and exact large BigInt');
  }
  let touched = 0;
  const hostile = { [Symbol.toPrimitive]() { touched++; return 1; } };
  for (const bad of [hostile, undefined, null, true, '1', Symbol(), NaN, Infinity, -1, 0.5,
    lane === 'u8' ? 256 : lane === 'usize64' ? 18446744073709551616n : 4294967296]) {
    for (const args of [[bad, 0], [0, bad]]) {
      let error;
      try { m.run(...args); } catch (caught) { error = caught; }
      check(error?.constructor === RangeError, 'invalid scalar rejected before private storage');
    }
  }
  check(touched === 0, 'no input coercion');
}
