// Shared extraction and replay inventory. Keep the native column order
// explicit where only a subset of functions is selected.
export const groups = {
  optionalWords: ['optional_vector', ['first','next']],
  optionalFlags: ['optional_bool_vector', ['first','next']],
  signedReads: ['numeric_vectors', ['signed_read','signed_first']],
  signedWrites: ['numeric_vectors', ['signed_put','signed_pack','signed_pass']],
  fixed: ['../llbc_temp_arrays', ['pair','repeat','arithmetic','offset','sum']],
  offsets: ['vector_offsets', ['after','before','far','flag']],
  index: ['vector_index', ['lookup','at','shared']],
  paired: ['paired_reads', ['sum','difference']],
  field: ['vector_field', ['head','enabled']],
  transfers: ['bool_vectors', ['moved','put','pack']],
  pushes: ['ordered_pushes', ['append','reorder','repeat','four']],
};
export function selection(key) {
  const [stem,names] = groups[key];
  if(key==='fixed')return {names,source:stem+'.rs',fixed:true};
  const update = key === 'transfers' || key === 'pushes' || key === 'signedWrites';
  const signed = key === 'signedReads' || key === 'signedWrites';
  return {
    names, update, signed, source:stem+'.rs',
    optional:key==='optionalWords'||key==='optionalFlags',
    mode:update?'--live-vector-updates':'--live-vector-reads',
    envelope:update?'live_aeneas_update':'live_aeneas_index',
  };
}
