// Shared Node/Chromium controls for the actual three source exports.
export function checkFreshVectors(api) {
  const ensure = (test, msg) => { if (!test) throw new Error(msg); };
  for (const [a, b] of [[0, 0], [0xffffffff, 3], [3, 0xffffffff], [77, 77]]) {
    const xs = api.append_two(a, b);
    ensure(Array.isArray(xs) && xs.length === 2 && xs[0] === a && xs[1] === b, 'append order');
    xs.length = 0;
    ensure(api.append_two(a, b).length === 2, 'escaped numeric vector');
  }
  for (const flag of [false, true]) {
    const flags = api.append_flag(flag);
    ensure(Array.isArray(flags) && flags.length === 1 && flags[0] === flag, 'flag');
    const rows = api.append_record(0xffffffff, flag);
    ensure(Array.isArray(rows) && rows.length === 1 && rows[0].id === 0xffffffff
      && rows[0].active === flag, 'nominal row');
    rows[0].active = !flag;
    rows.push(rows[0]);
    const again = api.append_record(0xffffffff, flag);
    ensure(again.length === 1 && again[0] !== rows[0] && again[0].active === flag, 'escaped row');
  }
  let invalid = 0;
  const opaque = new Proxy({}, {get() { throw new Error('unexpected coercion'); }});
  for (const [call, kind] of [
    [() => api.append_flag(opaque), TypeError],
    [() => api.append_flag(1), TypeError],
    [() => api.append_two(0, 2 ** 32), RangeError],
    [() => api.append_record(-1, opaque), RangeError],
    [() => api.append_record(1, opaque), TypeError],
    [() => api.append_two(1n, 0), RangeError],
  ]) {
    try { call(); }
    catch (error) { if (error instanceof kind) { invalid++; continue; } throw error; }
    throw new Error('invalid scalar accepted');
  }
  return invalid;
}
