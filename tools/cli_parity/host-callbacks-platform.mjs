export const handlers = [];
export function host_event_function(handler) {
  handlers.push(handler);
  return {raw:handlers.length};
}
export const host_timer_function = host_event_function;
