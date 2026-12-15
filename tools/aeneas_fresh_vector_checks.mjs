// Shared Node/Chromium controls for the actual three source exports.
const ensure = (test, msg) => { if (!test) throw new Error(msg); };
function checkFreshPrimitives(api) {
  for (const [a, b] of [[0, 0], [0xffffffff, 3], [3, 0xffffffff], [77, 77]]) {
    const xs = api.append_two(a, b);
    ensure(Array.isArray(xs) && xs.length === 2 && xs[0] === a && xs[1] === b, 'append order');
    xs.length = 0;
    ensure(api.append_two(a, b).length === 2, 'escaped numeric vector');
  }
  for (const flag of [false, true]) {
    const flags = api.append_flag(flag);
    ensure(Array.isArray(flags) && flags.length === 1 && flags[0] === flag, 'flag');
  }
  const method = Object.getOwnPropertyDescriptor(Array.prototype, 'push');
  let receiver, result, reads = 0;
  try {
    Object.defineProperty(Array.prototype, 'push', {configurable:true, get() {
      reads++;
      receiver = this;
      return method.value;
    }});
    result = api.append_two(3, 5);
  } finally { Object.defineProperty(Array.prototype, 'push', method); }
  ensure(reads === 2 && result === receiver, 'method lookup and returned receiver');
}

export function checkFreshVectors(api) {
  checkFreshPrimitives(api);
  for (const flag of [false, true]) {
    const rows = api.append_record(0xffffffff, flag);
    ensure(Array.isArray(rows) && rows.length === 1 && rows[0].id === 0xffffffff
      && rows[0].active === flag, 'nominal row');
    rows[0].active = !flag;
    rows.push(rows[0]);
    const again = api.append_record(0xffffffff, flag);
    ensure(again.length === 1 && again[0] !== rows[0] && again[0].active === flag, 'escaped row');
  }
  const method = Object.getOwnPropertyDescriptor(Array.prototype, 'push');
  let receiver, item, result;
  try {
    Object.defineProperty(Array.prototype, 'push', {configurable:true, value(row) {
      receiver = this;
      item = row;
      row.active = !row.active;
      return method.value.call(this, row);
    }});
    result = api.append_record(7, false);
  } finally { Object.defineProperty(Array.prototype, 'push', method); }
  ensure(result === receiver && result[0] === item && item.id === 7 && item.active, 'public row identity');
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

// Also runs on the browser artifacts from the unchanged text_sequence.rs.
export function checkFreshText(api) {
  const check = (got, expected) => {
    if (!Array.isArray(got) || got.length !== expected.length ||
        expected.some((x,i) => got[i] !== x)) throw new Error('fresh text order');
  };
  const a = 'e\u0301', b = '\0💚', c = '\u{10ffff}';
  check(api.pair(a, b), [a, b]);
  check(api.repeat(b), [b, b]);
  const first = api.reordered(a, b, c);
  check(first, [b, a, c, b]);
  first.length = 0;
  check(api.reordered(a, b, c), [b, a, c, b]);
  const original = Object.getOwnPropertyDescriptor(Array.prototype, 'push');
  const fault = {};
  let caught, receiver;
  try {
    Object.defineProperty(Array.prototype, 'push', {configurable:true, value(x) {
      receiver = this;
      if (this.length) throw fault;
      return original.value.call(this, x);
    }});
    api.pair(a, b);
  } catch (error) { caught = error; }
  finally { Object.defineProperty(Array.prototype, 'push', original); }
  if (caught !== fault) throw new Error('push exception lost');
  check(receiver, [a]);
  for (const bad of ['\ud800', '\udfff', 0, null, undefined, new String('x'), {}]) {
    try { api.pair(a, bad); }
    catch (error) {
      if (error instanceof TypeError && error.message === 'Invalid Rust value') continue;
      throw error;
    }
    throw new Error('invalid text accepted');
  }
}
