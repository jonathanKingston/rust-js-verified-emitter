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
  if (!(pair !== null && typeof pair === "object" && !Array.isArray(pair) && Object.hasOwn(pair, "left") && Number.isInteger(pair.left) && pair.left >= 0 && pair.left <= 0xffffffff && Object.hasOwn(pair, "right") && Number.isInteger(pair.right) && pair.right >= 0 && pair.right <= 0xffffffff)) throw new TypeError("Invalid Rust value");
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
  let v0, v3;
  first.left = 7;
  v3 = $add(second.left, 1);
  second.left = v3;
  return first.left;
}

export { $f24 as observe_then_write };
