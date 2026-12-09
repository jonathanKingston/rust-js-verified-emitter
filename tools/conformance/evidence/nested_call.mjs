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
  if (!(outer !== null && typeof outer === "object" && !Array.isArray(outer) && Object.hasOwn(outer, "pair") && outer.pair !== null && typeof outer.pair === "object" && !Array.isArray(outer.pair) && Object.hasOwn(outer.pair, "left") && Number.isInteger(outer.pair.left) && outer.pair.left >= 0 && outer.pair.left <= 0xffffffff && Object.hasOwn(outer.pair, "right") && Number.isInteger(outer.pair.right) && outer.pair.right >= 0 && outer.pair.right <= 0xffffffff && Object.hasOwn(outer, "saved") && Number.isInteger(outer.saved) && outer.saved >= 0 && outer.saved <= 0xffffffff)) throw new TypeError("Invalid Rust value");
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

export { $f25 as nested_call };
