// Correct the pinned printer's UTF-8 operands in two checked forms.
// Neither the unescaped text nor arbitrary Lean is parsed as code.
import assert from 'node:assert/strict';

function printed(text) {
  const escapes = new Map([[8, '\\b'], [9, '\\t'], [10, '\\n'], [13, '\\r'], [92, '\\\\']]);
  return '"' + Array.from(Buffer.from(text), b => escapes.get(b) ??
    (b >= 32 && b <= 126 ? String.fromCharCode(b) : '\\' + String(b).padStart(3, '0'))).join('') + '"';
}
function quoted(text) {
  return '"' + text.replace(/[\x00-\x1f"\\\x7f]/g, c =>
    '\\x' + c.charCodeAt(0).toString(16).padStart(2, '0')) + '"';
}

function literal(ref, globals) {
  assert.equal(ref.kind, 'Shared');
  const {id} = ref.place.kind.Global;
  const global = globals[id];
  assert.equal(global.def_id, id);
  assert.equal(global.item_meta.name.at(-1).Builtin[0], 'PromotedConst');
  const {kind, ty} = global.value.Untagged;
  assert.equal(ty.Untagged.Adt.builtin, 'Str');
  assert.equal(typeof kind.Str, 'string');
  assert.equal(Buffer.from(kind.Str).toString(), kind.Str, 'invalid Unicode scalar');
  assert.deepEqual(ref.ptr_metadata.Const.Untagged.kind.Integer.Unsigned,
    ['Usize', String(Buffer.byteLength(kind.Str))], 'incorrect UTF-8 length');
  return kind.Str;
}

export function promotedChoice(source, doc) {
  assert.equal(doc.charon_version, '0.1.336');
  assert.equal(doc.has_errors, false);
  const {preset, fun_decls: functions, global_decls: globals} = doc.translated;
  assert.equal(preset, 'Aeneas');
  const choices = functions.flatMap(fn => fn?.body?.Structured?.body?.statements ?? [])
    .map(s => s.kind.Switch).filter(Boolean);
  assert.equal(choices.length, 1, 'expected one promoted string selection');
  const [{data, branches}] = choices;
  assert.equal(branches.length, 2);
  assert.equal(data.scrutinee.Value.Move.ty.Untagged.Scalar, 'Bool');
  assert.equal(data.fallback, 0);
  assert.deepEqual(data.branches, [[{Untagged: {kind: {Bool: false}, ty: {Untagged: {Scalar: 'Bool'}}}}, 1]]);
  const ids = new Set();
  const values = branches.map(({statements}) => {
    const refs = statements.map(s => s.kind.Assign?.[1]?.Ref).filter(r => r?.place.kind.Global);
    assert.equal(refs.length, 1, 'expected one promoted global per branch');
    const [ref] = refs;
    ids.add(ref.place.kind.Global.id);
    return literal(ref, globals);
  });
  assert.equal(ids.size, 2, 'duplicate promoted global');
  assert.equal(globals.filter(Boolean).length, ids.size, 'unmatched promoted global');
  const heads = ['then', 'else'];
  const lines = source.split('\n');
  const positions = lines.flatMap((line, i) => line.includes('toStr') ? [i] : []);
  assert.equal(positions.length, 2, 'unmatched source literal');
  assert.equal(positions[1], positions[0] + 1);
  for (const [i, pos] of positions.entries()) {
    const prefix = '    ' + heads[i] + ' ok (toStr ';
    assert.equal(lines[pos], prefix + printed(values[i]) + ')', 'promoted literal or branch mismatch');
    lines[pos] = prefix + quoted(values[i]) + ')';
  }
  return {source: lines.join('\n'), bytes: values.map(value => [...Buffer.from(value)])};
}

// The single-operand form is broken across two lines by the same printer.
// Bind only the exact declared conversion, leaving its argument for the
// source and encoding proofs. No new external is introduced here.
export function ownedLiteral(source, doc) {
  assert.equal(doc.charon_version, '0.1.336');
  assert.equal(doc.has_errors, false);
  assert.equal(doc.translated.preset, 'Aeneas');
  const entries = doc.translated.global_decls.filter(Boolean);
  assert.equal(entries.length, 1);
  const calls = doc.translated.fun_decls.flatMap(fn => fn?.body?.Structured?.body?.statements ?? []);
  const refs = calls.map(s => s.kind.Assign?.[1]?.Ref).filter(r => r?.place.kind.Global);
  assert.equal(refs.length, 1);
  const [ref] = refs;
  const text = literal(ref, doc.translated.global_decls);
  const prefix = '  alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr\n    ';
  const lines = source.split('\n');
  const locations = lines.flatMap((s, i) => s.includes('toStr') ? [i] : []);
  assert.equal(locations.length, 1, 'unmatched source literal');
  const [pos] = locations;
  assert.equal(lines.slice(pos, pos+2).join('\n'), prefix + printed(text) + ')', 'promoted String spelling');
  lines[pos+1] = '    ' + quoted(text) + ')';
  return {source: lines.join('\n'), bytes: [...Buffer.from(text)]};
}
