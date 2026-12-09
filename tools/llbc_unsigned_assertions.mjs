// Shared Node/browser assertions for freshly extracted LLBC unsigned modules.
// This handwritten test adapter is neither generated code nor a source proof.
export function checkLlbcUnsigned(m, bits) {
  const check = (condition, message) => { if (!condition) throw Error(message); };
  const rejects = action => {
    let error;
    try { action(); } catch (caught) { error = caught; }
    check(error?.constructor === RangeError, 'expected unsigned RangeError');
  };
  check(bits === 32 || bits === 64, 'explicit source pointer profile');
  const maximum = bits === 64 ? 18446744073709551615n : 4294967295;
  check(m.full_width() === maximum && m.size(maximum) === maximum, 'full-width source literal/identity');
  check(m.byte(255) === 255 && m.widen_byte(255) === 255, 'u8 identity/widening');
  check(m.widen_word(4294967295) === 4294967295 && m.byte_word(255) === 255, 'Number widening');
  check(m.word_byte(4294967295) === 255 && m.narrow_byte(maximum) === 255 &&
    m.narrow_word(maximum) === 4294967295, 'full-width source narrowing');
  check(m.eq_size(maximum, maximum) && !m.ne_size(maximum, maximum), 'source equality');
  check(m.lt_size(0, maximum) && m.le_size(maximum, maximum) &&
    m.gt_size(maximum, 0) && m.ge_size(maximum, maximum), 'all source order comparisons');
  check(m.select(maximum, 0, true) === maximum && m.select(maximum, 0, false) === 0,
    'source Boolean branch');
  check(m.called(maximum) === maximum && m.rotate(1, 0, maximum) === maximum &&
    m.rotate(2, maximum, 0) === maximum, 'source calls and simultaneous loop transfer');
  const snapshot = m.snapshot(maximum, 255);
  check(snapshot.byte === 255 && snapshot.size === maximum && snapshot.low === 4294967295,
    'source record field representations');
  snapshot.size = 0;
  check(m.snapshot(maximum, 255).size === maximum, 'fresh public record snapshot');
  for (const name of ['byte', 'size', 'widen_byte', 'widen_word', 'narrow_byte', 'narrow_word', 'byte_word', 'word_byte', 'called']) {
    check(Object.is(m[name](-0), -0), name + ' preserves Number -0');
  }
  check(Object.is(m.snapshot(-0, 255).size, -0), 'source record preserves signed zero');
  let touched = 0;
  const hostile = {[Symbol.toPrimitive]() { touched++; return 1; }};
  for (const f of [m.byte, m.size, m.widen_byte, m.widen_word, m.narrow_byte, m.narrow_word]) {
    for (const value of [hostile, '1', true, null, undefined, NaN, Infinity, -1, 0.5]) rejects(() => f(value));
  }
  rejects(() => m.select(hostile, 1, false));
  rejects(() => m.byte(1n));
  check(touched === 0, 'unused branch arguments and hostile values never coerce');
  if (bits === 64) {
    check(m.size(1n) === 1 && m.eq_size(1n, 1), 'small BigInt normalizes before equality');
    check(m.size(9007199254740991n) === 9007199254740991 &&
      m.size(9007199254740992n) === 9007199254740992n, 'canonical representation threshold');
    check(!m.eq_size(9007199254740992n, 9007199254740993n), 'large equality never rounds');
    rejects(() => m.size(9007199254740992));
    const original = globalThis.Number;
    const converted = [];
    function tracked(value) { converted.push(value); return original(value); }
    tracked.isInteger = original.isInteger;
    globalThis.Number = tracked;
    try {
      for (const value of [-1n, 2n ** 64n, 2n ** 128n]) {
        rejects(() => m.size(value));
        rejects(() => m.narrow_byte(value));
      }
      check(converted.length === 0, 'full BigInt bounds precede Number conversion');
      check(m.size(maximum) === maximum && converted.length === 0, 'large identity never converts');
      check(m.narrow_byte(maximum) === 255 && converted.length === 1 && converted[0] === 255n,
        'u8 remainder precedes bounded conversion');
      converted.length = 0;
      check(m.narrow_word(maximum) === 4294967295 && converted.length === 1 && converted[0] === 4294967295n,
        'u32 remainder precedes bounded conversion');
    } finally { globalThis.Number = original; }
  } else {
    for (const value of [1n, 2 ** 32]) rejects(() => m.size(value));
  }
}
