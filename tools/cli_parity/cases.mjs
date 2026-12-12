// Keep this inventory independent of the extracted declaration list and #213.
export const roots = {
  counter: ['update_count','update_mut'],
  host: ['render','panic_if_requested','indexed_value'],
  typed_host: ['find','absent','evaluation_order'],
  host_callbacks: ['mount','handle'],
  guard_order: ['guard_order','other_slice','comparison_order','false_only'],
  todo: ['new_model','dispatch','edit','set_all','clear_completed','view','snapshot','restore'],
  unsigned: ['byte','size','widen_byte','widen_word','narrow_byte','narrow_word','byte_word','word_byte',
    'full_width','eq_size','ne_size','lt_size','le_size','gt_size','ge_size','select','called','snapshot','rotate'],
};
roots.todo_json_fixture = [...roots.todo,'encode','decode'];

export const profiles = Array.from({length:8}, (_, i)=>({
  readable_locals:Boolean(i & 1), compact_locals:Boolean(i & 2), checked_add_only:Boolean(i & 4),
}));

// The ordinary legacy fixture contracts in test_host_callbacks.py and test_typed_host.py.
export const callbacks = {
  owned_collections:true,
  callback_state:'mount',
  imports:{
    host_event_function:['./host-callbacks-platform.mjs','host_event_function'],
    host_timer_function:['./host-callbacks-platform.mjs','host_timer_function'],
  },
  host_signatures:{
    host_event_function:[['fn(&mut state,{raw:u32})'],'{raw:u32}'],
    host_timer_function:[['fn(&mut state)'],'{raw:u32}'],
  },
};
export const typed = {
  owned_collections:true,
  imports:{query_value:['./typed-host-platform.mjs','query_value'],mark:['./typed-host-platform.mjs','mark']},
  host_signatures:{query_value:[['u32'],'?text'],mark:[['u32'],'u32']},
};

export const callbackErrors = [
  ['state-absent', b=>delete b.callback_state, 'on_click: function pointers need a checked callback state',
    'host parameter of host_event_function: host callback requires an authorized state export'],
  ['state-scalar', b=>b.callback_state='handle', 'register: callback state export "handle" must return a record',
    'host parameter of host_event_function: host callback state export must have a safe closed Rust signature'],
  ['state-missing', b=>b.callback_state='missing', 'register: callback state export "missing" must resolve uniquely',
    'host parameter of host_event_function: host callback state export must resolve uniquely'],
  ['wrong-timer', b=>b.host_signatures.host_timer_function[0]=['fn(&mut state,{raw:u32})'],
    'mount: host signature disagrees with checked bindings for "host_timer_function"',
    'host schema disagrees with authorized capability: host_timer_function'],
  ['missing-import', b=>delete b.imports.host_timer_function,'mount: missing host import for "host_timer_function"',
    'host import/signature inventory differs'],
];

// Exact local bytes of the audited two-root counter, host and .d.mts companions.
// The JsCore certificate covers only counter.mjs. Keep these independent of a live rebuild.
export const reviewed = {
  counter:['274dac7c44c3b599c91734c0fbab7ea83ed83a66572a00179557addbe9e4b331',
    '666b18a22c6dbbabdbd3d5e4e06f067cfac4797fcaa24adfcce7b07598b56f1c'],
  host:['45f91dee28345a35aabc9277205848ee503f0451b9af7b865a0f06b3f15127aa',
    '81bf2e02e6db2599b0afe4ab7ad31b14d7b555f1c34553b111df0a6430719422'],
};

export const usage = 'usage: llbc-emit-js --shared INPUT.llbc OUTPUT.mjs BINDINGS.json [--canonical-output] [--with INPUT.llbc OUTPUT.mjs] [--host-bindings POLICY.json [--wire-views --external-views] | --owned-payloads]';
