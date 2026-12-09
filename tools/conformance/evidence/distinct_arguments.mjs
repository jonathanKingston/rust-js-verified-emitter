// Generated from Charon LLBC.
import { addU32 as $add } from "./scalar.mjs";

function $f20(pair) {
  let v0, v2;
  v2 = $add(pair.left, 1);
  pair.left = v2;
  return undefined;
}

function $f21(pair) {
  let v0;
  return pair.left;
}

function $f22(left) {
  let v0, pair, v4, v5, v6;
  pair = { left: left, right: 0 };
  v6 = pair;
  v5 = v6;
  v4 = $f20(v5);
  return pair.left;
}

function $f23(pair) {
  let v0, v2, v3;
  pair.right = 7;
  v3 = pair;
  v2 = $f20(v3);
  return undefined;
}

function $f24(pair) {
  let v0, before, v3, v4, v5;
  v3 = pair;
  before = $f21(v3);
  v5 = pair;
  v4 = $f20(v5);
  return before;
}

function $f25(outer) {
  let v0, before, v3, v4, v5;
  before = outer.pair.left;
  v5 = outer.pair;
  v4 = v5;
  v3 = $f20(v4);
  outer.saved = before;
  return outer.pair.left;
}

function $f26(first, second) {
  if (!(first !== null && typeof first === "object" && !Array.isArray(first) && Object.hasOwn(first, "left") && Number.isInteger(first.left) && first.left >= 0 && first.left <= 0xffffffff && Object.hasOwn(first, "right") && Number.isInteger(first.right) && first.right >= 0 && first.right <= 0xffffffff)) throw new TypeError("Invalid Rust value");
  if (!(second !== null && typeof second === "object" && !Array.isArray(second) && Object.hasOwn(second, "left") && Number.isInteger(second.left) && second.left >= 0 && second.left <= 0xffffffff && Object.hasOwn(second, "right") && Number.isInteger(second.right) && second.right >= 0 && second.right <= 0xffffffff)) throw new TypeError("Invalid Rust value");
  let v0, v3;
  first.left = 7;
  v3 = $add(second.left, 1);
  second.left = v3;
  return first.left;
}

export { $f26 as distinct_arguments };
