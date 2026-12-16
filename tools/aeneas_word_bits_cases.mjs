// One deterministic input stream for native Rust, Node and Chromium.
const checkedShifts = {
  shl_u32: ['u32', 'u32'], shr_u32: ['u32', 'u32'],
  shl_i32: ['i32', 'u32'], shr_i32: ['i32', 'u32'],
  shr_by_i32: ['u32', 'i32'],
};
const checkedNames = ['u32', 'i32'].flatMap(ty =>
  ['and', 'or', 'xor', 'not'].map(op => op + '_' + ty)).concat(Object.keys(checkedShifts));
const wrappingNames = ['u32', 'i32'].flatMap(ty =>
  ['add', 'sub', 'mul', 'shl', 'shr'].map(op => 'wrapping_' + op + '_' + ty));
const wrappingShifts = Object.fromEntries(wrappingNames.filter(n => n.startsWith('wrapping_sh'))
  .map(n => [n, [n.slice(-3), 'u32']]));

function wordCases(names, shifts, checkedCounts) {
  function types(name) {
    return shifts[name] ?? Array(name.startsWith('not_') ? 1 : 2).fill(name.slice(-3));
  }

  function samples(includeNegativeZero = false) {
    const rows = [];
    for (const name of names) {
      const words = [0, -0, 1, 2, 0x55555555, 0xaaaaaaaa, 0x7fffffff,
        0x80000000, 0x80000001, 0xfffffffe, 0xffffffff];
      // Rust's integer input stream cannot distinguish -0. The i32 ABI
      // rejects it while u32 accepts it, so retain all such pairs separately.
      const counts = [0, -0, 1, 2, 15, 30, 31, 32, 33, 63, 64, 0x7fffffff, 0x80000000, 0xffffffff];
      const as = (list, ty) => ty === 'u32' ? list :
        list.map(n => Object.is(n, -0) ? (includeNegativeZero ? n : 0x60000001) : n | 0);
      const [value, count] = types(name);
      for (const a of as(words, value)) {
        if (!count) rows.push([name, a]);
        else for (const b of as(shifts[name] ? counts : words, count)) rows.push([name, a, b]);
      }
    }
    return rows;
  }

  function check(api, native) {
    const rows = samples();
    const results = native.trim().split('\n');
    if (results.length !== rows.length || !results.every(r => /^(?:-?\d+|panic)$/.test(r)))
      throw Error('incomplete native word inventory');
    let panics = 0;
    for (const [i, [name, ...args]] of rows.entries()) {
      const badCount = checkedCounts && Boolean(shifts[name]) && (args[1] < 0 || args[1] >= 32);
      if ((results[i] === 'panic') !== badCount) throw Error('unexpected native result ' + i);
      if (badCount) {
        try { api[name](...args); } catch (e) {
          if (e.constructor !== Error || e.message !== 'Rust panic') throw e;
          panics++;
          continue;
        }
        throw Error('masked invalid shift count ' + i);
      }
      if (!Object.is(api[name](...args), Number(results[i]))) throw Error('word mismatch ' + i);
    }
    let invalid = 0;
    for (const name of names) {
      const signature = types(name);
      const args = signature.map(() => 0);
      const opaque = {valueOf() { throw Error('coercion'); }};
      for (const [i, ty] of signature.entries()) {
        const range = ty === 'u32' ? [-1, 4294967296] : [-2147483649, 2147483648];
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
      if (!types(name).some((ty, i) => ty === 'i32' && Object.is(args[i], -0))) continue;
      try { api[name](...args); } catch (e) {
        if (!(e instanceof RangeError) || e.message !== 'Expected a Rust i32') throw e;
        signedZero++;
        continue;
      }
      throw Error('accepted signed negative zero ' + name);
    }
    return {valid: rows.length, panics, invalid, signedZero};
  }
  return {names, samples, check};
}

export const {names, samples, check} = wordCases(checkedNames, checkedShifts, true);
export const wrapping = wordCases(wrappingNames, wrappingShifts, false);
