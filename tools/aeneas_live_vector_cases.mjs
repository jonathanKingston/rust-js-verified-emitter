// Shared extraction and replay inventory. Keep the native column order
// explicit where only a subset of functions is selected.
export const groups = {
  offsets: ['vector_offsets', ['after','before','far','flag']],
  index: ['vector_index', ['lookup','at','shared']],
  paired: ['paired_reads', ['sum','difference']],
  field: ['vector_field', ['head','enabled']],
  transfers: ['bool_vectors', ['moved','put','pack']],
  pushes: ['ordered_pushes', ['append','reorder','repeat','four']],
};
export function selection(key) {
  const [stem,names] = groups[key];
  const update = key === 'transfers' || key === 'pushes';
  return {
    names, update, source:stem+'.rs',
    mode:update?'--live-vector-updates':'--live-vector-reads',
    envelope:update?'live_aeneas_update':'live_aeneas_index',
  };
}
