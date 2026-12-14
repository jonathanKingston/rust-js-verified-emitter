// Same checked u32 ABI as the project's scalar runtime.
export function addU32(a, b) {
  if (a + b > 4294967295) throw Error("Rust panic");
  return a + b;
}
export function subU32(a, b) {
  if (a < b) throw Error("Rust panic");
  return a - b;
}
export const ltU32 = (a, b) => a < b,
  gtU32 = (a, b) => a > b;
