// One deterministic input stream for native Rust, Node and Chromium.
export const names = ['u32', 'i32'].flatMap(ty =>
  ['and', 'or', 'xor', 'not'].map(op => op + '_' + ty));

export function samples(includeNegativeZero = false) {
  const rows = [];
  for (const name of names) {
    const words = [0, -0, 1, 2, 0x55555555, 0xaaaaaaaa, 0x7fffffff,
      0x80000000, 0x80000001, 0xfffffffe, 0xffffffff];
    // Rust's integer input stream cannot distinguish -0. The i32 ABI
    // rejects it while u32 accepts it, so retain all such pairs separately.
    const values = name.endsWith('_u32') ? words :
      words.map(n => Object.is(n, -0) ? (includeNegativeZero ? n : 0x60000001) : n | 0);
    for (const a of values) {
      if (name.startsWith('not_')) rows.push([name, a]);
      else for (const b of values) rows.push([name, a, b]);
    }
  }
  return rows;
}

export function check(api, native) {
  const rows = samples();
  const results = native.trim().split('\n');
  if (results.length !== rows.length || !results.every(r => /^-?\d+$/.test(r)))
    throw Error('incomplete native word inventory');
  for (const [i, [name, ...args]] of rows.entries()) {
    if (!Object.is(api[name](...args), Number(results[i]))) throw Error('word mismatch ' + i);
  }
  let invalid = 0;
  for (const name of names) {
    const ty = name.slice(-3);
    const args = name.startsWith('not_') ? [0] : [0, 0];
    const range = ty === 'u32' ? [-1, 4294967296] : [-2147483649, 2147483648];
    const opaque = {valueOf() { throw Error('coercion'); }};
    for (const i of args.keys()) {
      for (const value of [...range, NaN, Infinity, 0.5, 1n, '0', true, undefined, null, opaque]) {
        const input = args.slice();
        input[i] = value;
        try { api[name](...input); } catch (e) {
          if (!(e instanceof RangeError) || e.message !== 'Expected a Rust ' + ty) throw e;
          invalid++;
          continue;
        }
        throw Error('missing boundary refusal ' + name);
      }
    }
  }
  let signedZero = 0;
  for (const [name, ...args] of samples(true)) {
    if (!name.endsWith('_i32') || !args.some(n => Object.is(n, -0))) continue;
    try { api[name](...args); } catch (e) {
      if (!(e instanceof RangeError) || e.message !== 'Expected a Rust i32') throw e;
      signedZero++;
      continue;
    }
    throw Error('accepted signed negative zero ' + name);
  }
  return {valid: rows.length, invalid, signedZero};
}
