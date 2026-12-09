// Shared Node/browser checks. These are generated-module tests, not runtime helpers.
export const names = 'await break case catch class const continue debugger default delete do else enum export extends false finally for function if import in instanceof new null return super switch this throw true try typeof var void while with yield let static implements interface package private protected public eval arguments normal _under $Export0 $Export0$'.split(' ');
export function checkExports(module, reference) {
  const assert = (condition, message) => { if (!condition) throw new Error(message); };
  assert(Object.keys(module).sort().join('|') === [...names].sort().join('|'), 'Unexpected export surface');
  for (const name of names) {
    for (const n of [0, -0, 1, 9, 10, 11, 2147483648, 4294967295]) {
      for (const up of [false, true]) {
        assert(Object.is(module[name](n, up), reference(n, up)), `${name}: result mismatch`);
      }
    }
    for (const [n, up, constructor, message] of [
      [-1, true, RangeError, 'Expected a Rust u32'],
      [1, 0, TypeError, 'Expected a Rust bool'],
      [NaN, null, RangeError, 'Expected a Rust u32'],
    ]) {
      let caught;
      try { module[name](n, up); } catch (error) { caught = error; }
      assert(caught instanceof constructor && caught.message === message, `${name}: boundary mismatch`);
    }
  }
}
