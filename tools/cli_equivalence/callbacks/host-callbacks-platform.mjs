// A host probe for re-entry, lifetime and result alias checks.
export const calls=[];
export let invoke;
export function reset(next) {
  calls.length=0;
  invoke=next;
}
function dispatch(kind,handler) {
  calls.push({kind,handler});
  return invoke?invoke(kind,handler,calls.length):{raw:calls.length};
}
export function host_event_function(handler){return dispatch('event',handler)}
export function host_timer_function(handler){return dispatch('timer',handler)}
