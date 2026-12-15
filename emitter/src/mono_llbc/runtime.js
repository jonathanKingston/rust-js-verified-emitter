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
function $mut(a) { return Array.from({length: a.length}, (_, i) => $slot(a, i)); }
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
