// Test-only dependency for fault injection against unchanged emitted files.
export let query_value,mark;
export function install(query,record) {
  query_value=query;
  mark=record;
}
