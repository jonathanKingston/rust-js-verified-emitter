// Diagnostic handbuilt Core ABI checks, not extracted-Rust conformance or timings.
// Shared by Node and the browser document; profiles must be selected explicitly.
export function checkUnsigned(m, bits) {
  const check = (ok, message) => { if (!ok) throw Error(message); };
  const rejects = action => {
    let error;
    try { action(); } catch (caught) { error = caught; }
    check(error?.constructor === RangeError, 'unsigned admission must throw RangeError');
  };
  check(bits === 32 || bits === 64, 'explicit pointer profile');
  check(Object.keys(m).sort().join(',') ===
    'byte,equal_size,full_width,narrow_byte,narrow_word,size,widen_byte,widen_word',
    'only declared exports');
  check(m.byte(255) === 255 && m.size(4294967295) === 4294967295, 'bounded identity');
  check(m.widen_byte(255) === 255 && m.widen_word(4294967295) === 4294967295,
    'representation-identical widening');
  check(m.narrow_byte(305419896) === 120 && m.narrow_word(4294967295) === 4294967295,
    'unsigned narrowing');
  check(m.equal_size(1, 1) === true && m.equal_size(1, 2) === false, 'strict equality');
  for (const name of ['byte', 'size', 'widen_byte', 'widen_word', 'narrow_byte', 'narrow_word']) {
    check(Object.is(m[name](-0), -0), `${name} preserves Number -0`);
  }
  check(m.equal_size(-0, 0) === true, 'Rust equality ignores zero sign');

  let touched = 0;
  const hostile = {
    [Symbol.toPrimitive]() { touched++; return 1; },
    valueOf() { touched++; return 1; },
  };
  for (const f of [m.byte, m.size, m.widen_byte, m.widen_word, m.narrow_byte, m.narrow_word]) {
    for (const value of [undefined, null, true, '1', Symbol(), hostile, {}, [], NaN,
      Infinity, -Infinity, -1, 0.5]) rejects(() => f(value));
    check(f(1, hostile) === 1, 'extra argument remains unused');
  }
  for (const value of [256, 1n, 255n]) rejects(() => m.byte(value));
  for (const value of [4294967296, 1n]) rejects(() => m.widen_word(value));
  check(touched === 0, 'public guards never coerce hostile inputs');

  if (bits === 32) {
    check(m.full_width() === 4294967295, 'full usize32 literal is Number');
    for (const value of [1n, -1n, 2n ** 64n - 1n, 4294967296]) rejects(() => m.size(value));
  } else {
    check(m.full_width() === 18446744073709551615n, 'full usize64 literal is BigInt');
    check(m.size(0n) === 0 && m.size(1n) === 1, 'small BigInt admission normalizes');
    check(m.size(9007199254740991n) === 9007199254740991, 'last safe Number');
    check(m.size(9007199254740992n) === 9007199254740992n, 'first BigInt lane');
    check(m.size(18446744073709551615n) === 18446744073709551615n, 'full-width identity');
    check(m.equal_size(1n, 1) === true, 'normalization precedes strict equality');
    check(m.equal_size(9007199254740992n, 9007199254740993n) === false,
      'large equality never rounds');
    check(m.narrow_byte(18446744073709551615n) === 255 &&
      m.narrow_word(18446744073709551615n) === 4294967295, 'full-width modulo before Number');
    check(m.narrow_byte(9007199254740991) === 255 &&
      m.narrow_word(9007199254740991) === 4294967295, 'safe Number modulo');
    rejects(() => m.size(9007199254740992));

    const originalNumber = globalThis.Number;
    const conversions = [];
    function trackedNumber(value) { conversions.push(value); return originalNumber(value); }
    trackedNumber.isInteger = originalNumber.isInteger;
    globalThis.Number = trackedNumber;
    try {
      for (const value of [-1n, 18446744073709551616n, 2n ** 128n]) {
        rejects(() => m.size(value));
        rejects(() => m.narrow_byte(value));
      }
      check(conversions.length === 0, 'full BigInt bounds precede every Number conversion');
      check(m.size(18446744073709551615n) === 18446744073709551615n &&
        conversions.length === 0, 'large canonical values never convert');
      check(m.size(1n) === 1 && conversions.length === 1 && conversions[0] === 1n,
        'only admitted small BigInt normalizes');
      conversions.length = 0;
      check(m.narrow_byte(18446744073709551615n) === 255 &&
        conversions.length === 1 && conversions[0] === 255n, 'u8 remainder before conversion');
      conversions.length = 0;
      check(m.narrow_word(18446744073709551615n) === 4294967295 &&
        conversions.length === 1 && conversions[0] === 4294967295n,
        'u32 remainder before conversion');
    } finally {
      globalThis.Number = originalNumber;
    }
    check(globalThis.Number === originalNumber, 'instrumentation restores Number');
  }
}
