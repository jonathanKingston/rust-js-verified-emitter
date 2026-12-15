function $panic() { throw new Error("Rust panic"); }
function $index(a, n) {
  if (!Number.isSafeInteger(n) || n < 0 || n >= a.length) $panic();
  return n;
}

// Represent &mut scalar elements by their location, including the captured
// position in ArrayBuilder. Reborrows preserve the original location.
class $Slot {
  constructor(array, i) { this.array = array; this.i = i; }
  get value() { return this.array[this.i]; }
  set value(x) { this.array[this.i] = x; }
}
function $slot(a, i) { return new $Slot(a, $index(a, i)); }
function* $mut(a) {
  for (let i = 0; i < a.length; ++i) yield $slot(a, i);
}
function* $enumerate(items) {
  let i = 0;
  for (const value of items) yield [i++, value];
}
function $each(items, state, call) {
  for (const item of items) call(state, [item]);
  return [];
}
function $whole(a, n) {
  if (n !== a.length) $panic();
  return a;
}
function $initialized(array) {
  for (let i = 0; i < array.length; ++i) {
    if (!Object.hasOwn(array, i) || !Number.isInteger(array[i]) ||
        array[i] < 0 || array[i] > 255) $panic();
  }
  return Uint8Array.from(array);
}
function $safe(x) {
  if (!Number.isSafeInteger(x) || x < 0) $panic();
  return x;
}

function $u64(x) {
  if (x < 0n || x > 0xffffffffffffffffn) $panic();
  return x;
}
function $shift(n, width) {
  if (n < 0 || n >= width) $panic();
  return n;
}
function $range(bytes, start, end) {
  if (start < 0 || start > end || end > bytes.length) $panic();
  return bytes.subarray(start, end);
}
// A flat byte slice cast to a block pointer becomes a list of views.
// A subsequent representation-preserving block cast keeps the same views.
function $blocks(bytes, n, stride) {
  if (stride <= 0 || n < 0) $panic();
  if (Array.isArray(bytes)) {
    if (n !== bytes.length || bytes.some(b => !(b instanceof Uint8Array) || b.length !== stride)) $panic();
    return bytes;
  }
  if (n * stride > bytes.length) $panic();
  return Array.from({length: n}, (_, i) => bytes.subarray(i * stride, (i + 1) * stride));
}
function $copy(dest, src) {
  if (dest.length !== src.length) $panic();
  dest.set(src);
  return [];
}
function $chunks(bytes, n) {
  if (n <= 0) $panic();
  return (function* () {
    for (let i = 0; i + n <= bytes.length; i += n) yield bytes.subarray(i, i + n);
  })();
}
function* $zip(left, right) {
  const it = right[Symbol.iterator]();
  for (const value of left) {
    const b = it.next();
    if (b.done) return;
    yield [value, b.value];
  }
}
function $next(it) {
  const x = it.next();
  return x.done ? {tag: 0} : {tag: 1, 0: x.value};
}
function $tryArray(a, n) {
  return a.length === n ? {tag: 0, 0: a.slice()} : {tag: 1};
}
function $unwrap(x) {
  if (x.tag !== 0) $panic();
  return x[0];
}
function $be(x, n) {
  const out = new Uint8Array(n);
  const view = new DataView(out.buffer);
  if (n === 8) view.setBigUint64(0, x);
  else view.setUint32(0, x);
  return out;
}
function $overwrite(dest, src) {
  if (dest.length !== src.length) $panic();
  for (let i = 0; i < src.length; ++i) dest[i] = src[i];
}
