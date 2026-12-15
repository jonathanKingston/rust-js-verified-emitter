function $panic() { throw new Error("Rust panic"); }
function $index(a, n) {
  if (!Number.isSafeInteger(n) || n < 0 || n >= a.length) $panic();
  return n;
}
