export const marks = [];
export function query_value(index) { return index === 1 ? null : {value:'café'}; }
export function mark(tag) {
  marks.push(tag);
  if (tag === 8 && fail) throw fail;
  return tag;
}
let fail;
export function setFailure(token) { fail = token; }
