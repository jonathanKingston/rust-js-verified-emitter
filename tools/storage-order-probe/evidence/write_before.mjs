// Generated from Charon LLBC.
import { addU32 as $add } from "./scalar.mjs";

function $f20(first, second) {
  if (!(first !== null && typeof first === "object" && !Array.isArray(first) && Object.hasOwn(first, "left") && Number.isInteger(first.left) && first.left >= 0 && first.left <= 0xffffffff && Object.hasOwn(first, "right") && Number.isInteger(first.right) && first.right >= 0 && first.right <= 0xffffffff)) throw new TypeError("Invalid Rust value");
  if (!(second !== null && typeof second === "object" && !Array.isArray(second) && Object.hasOwn(second, "left") && Number.isInteger(second.left) && second.left >= 0 && second.left <= 0xffffffff && Object.hasOwn(second, "right") && Number.isInteger(second.right) && second.right >= 0 && second.right <= 0xffffffff)) throw new TypeError("Invalid Rust value");
  let v0, v3;
  first.left = 7;
  v3 = $add(second.left, 1);
  second.left = v3;
  return first.left;
}

function $f21(first, second) {
  let v0, v3;
  v3 = $add(second.left, 1);
  second.left = v3;
  first.left = 7;
  return first.left;
}

export { $f20 as write_before };
