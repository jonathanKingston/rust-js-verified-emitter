//! Select the current js-dom surface and preserve its Rust API and host ABI.
use crate::{
    bindings::{Arg::*, Binding, Plan, Receiver::*, ResultPolicy, Rust, Scope},
    dictionary::Spec,
    idl::Idl,
    table::{self, Access::*, ArgumentAdapter, Overrides, Target::*},
};

pub const EVENT_LISTENER_OPTIONS: Spec = Spec {
    name: "EventListenerOptions",
    members: &["capture"],
};
/// `signal` needs an `AbortSignal` handle, which js-dom does not have yet.
pub const ADD_EVENT_LISTENER_OPTIONS: Spec = Spec {
    name: "AddEventListenerOptions",
    members: &["capture", "once", "passive"],
};
pub const SCROLL_INTO_VIEW_OPTIONS: Spec = Spec {
    name: "ScrollIntoViewOptions",
    members: &["behavior", "block", "inline", "container"],
};
pub const DICTIONARIES: [&Spec; 3] = [
    &EVENT_LISTENER_OPTIONS,
    &ADD_EVENT_LISTENER_OPTIONS,
    &SCROLL_INTO_VIEW_OPTIONS,
];

pub fn bindings(idl: &Idl<'_>) -> Result<Vec<Binding>, String> {
    const DEFAULT: Overrides = Overrides::NONE;
    const DATA_ID: &str = "data-id";
    let mut bindings = Vec::new();
    let mut select = |target, member, access, overrides| {
        bindings.extend(table::resolve(idl, target, member, access, overrides)?);
        Ok::<(), String>(())
    };

    select(
        Direct(QueryRoot),
        "querySelector",
        Method,
        Overrides {
            rust_name: Some("query_selector"),
            abi_name: Some("dom_query"),
            extra_wrapper: Some(("query_selector", Scope::DefaultRoot)),
            argument_names: &["selector"],
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Document),
        "createElement",
        Method,
        Overrides {
            rust_name: Some("create_element"),
            abi_name: Some("dom_create"),
            argument_names: &["tag"],
            arity: Some(1),
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        EventClosest,
        "closest",
        Method,
        Overrides {
            argument_names: &["selector"],
            throws: true,
            ..DEFAULT
        },
    )?;

    select(
        Direct(Element),
        "innerHTML",
        Write,
        Overrides {
            rust_name: Some("set_inner_html"),
            abi_name: Some("dom_html"),
            argument_names: &["html"],
            argument_types: &[(0, Rust::StaticStr)],
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "textContent",
        Write,
        Overrides {
            rust_name: Some("set_text_content"),
            abi_name: Some("dom_text"),
            argument_names: &["text"],
            argument_types: &[(0, Rust::Str)],
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "textContent",
        Write,
        Overrides {
            rust_name: Some("set_number_text"),
            abi_name: Some("dom_number_text"),
            adapter: Some(ArgumentAdapter {
                rust_inputs: &[("number", Rust::U32)],
                native_args: &[Stringify(1)],
            }),
            ..DEFAULT
        },
    )?;

    select(
        Direct(Element),
        "append",
        Method,
        Overrides {
            rust_name: Some("append_with_node_1"),
            abi_name: Some("dom_append"),
            receiver_name: Some("parent"),
            argument_names: &["child"],
            argument_types: &[(0, Rust::ElementRef)],
            arity: Some(1),
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "insertBefore",
        Method,
        Overrides {
            receiver_name: Some("parent"),
            argument_names: &["child", "next"],
            argument_types: &[(0, Rust::ElementRef), (1, Rust::ElementRef)],
            result: ResultPolicy::IgnoreNode,
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "firstElementChild",
        Read,
        Overrides {
            abi_name: Some("dom_first_child"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "nextElementSibling",
        Read,
        Overrides {
            abi_name: Some("dom_next_sibling"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "lastElementChild",
        Read,
        Overrides {
            abi_name: Some("dom_last_child"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "previousElementSibling",
        Read,
        Overrides {
            abi_name: Some("dom_previous_sibling"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "parentElement",
        Read,
        Overrides {
            abi_name: Some("dom_parent"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "removeChild",
        Method,
        Overrides {
            receiver_name: Some("parent"),
            argument_names: &["child"],
            argument_types: &[(0, Rust::ElementRef)],
            result: ResultPolicy::IgnoreNode,
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "replaceChildren",
        Method,
        Overrides {
            rust_name: Some("replace_children_with_node_1"),
            abi_name: Some("dom_replace_children"),
            receiver_name: Some("parent"),
            argument_names: &["child"],
            argument_types: &[(0, Rust::ElementRef)],
            arity: Some(1),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "replaceChildren",
        Method,
        Overrides {
            rust_name: Some("replace_children_with_node_0"),
            abi_name: Some("dom_clear_children"),
            receiver_name: Some("parent"),
            arity: Some(0),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "remove",
        Method,
        Overrides {
            abi_name: Some("dom_remove"),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "setAttribute",
        Method,
        Overrides {
            abi_name: Some("dom_attribute"),
            argument_names: &["name"],
            argument_types: &[(1, Rust::Str)],
            throws: true,
            ..DEFAULT
        },
    )?;

    // The numeric helpers hide the native attribute name from the Rust API.
    select(
        Direct(Element),
        "setAttribute",
        Method,
        Overrides {
            rust_name: Some("set_id"),
            abi_name: Some("dom_id"),
            adapter: Some(ArgumentAdapter {
                rust_inputs: &[("id", Rust::U32)],
                native_args: &[Literal(DATA_ID), Stringify(1)],
            }),
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "getAttribute",
        Method,
        Overrides {
            rust_name: Some("id"),
            abi_name: Some("dom_get_id"),
            adapter: Some(ArgumentAdapter {
                rust_inputs: &[],
                native_args: &[Literal(DATA_ID)],
            }),
            result: ResultPolicy::NumericId,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "getAttribute",
        Method,
        Overrides {
            argument_names: &["name"],
            ..DEFAULT
        },
    )?;
    for (member, abi_name, throws) in [
        ("hasAttribute", "dom_has_attribute", false),
        ("removeAttribute", "dom_remove_attribute", true),
        ("toggleAttribute", "dom_toggle_attribute", true),
    ] {
        select(
            Direct(Element),
            member,
            Method,
            Overrides {
                abi_name: Some(abi_name),
                argument_names: &["name"],
                arity: Some(1),
                throws,
                ..DEFAULT
            },
        )?;
    }
    select(
        Direct(Element),
        "toggleAttribute",
        Method,
        Overrides {
            rust_name: Some("toggle_attribute_with_force"),
            abi_name: Some("dom_toggle_attribute_with_force"),
            argument_names: &["name", "force"],
            arity: Some(2),
            throws: true,
            ..DEFAULT
        },
    )?;

    select(Direct(Element), "tagName", Read, DEFAULT)?;
    select(Direct(Element), "className", Property, DEFAULT)?;
    select(
        Direct(Element),
        "matches",
        Method,
        Overrides {
            argument_names: &["selector"],
            throws: true,
            ..DEFAULT
        },
    )?;
    select(
        Direct(Element),
        "contains",
        Method,
        Overrides {
            argument_names: &["other"],
            argument_types: &[(0, Rust::ElementRef)],
            ..DEFAULT
        },
    )?;

    // Element.classList hands Rust a DomTokenList handle, as in web-sys.
    select(
        Direct(Element),
        "classList",
        Read,
        Overrides {
            abi_name: Some("dom_class_list"),
            ..DEFAULT
        },
    )?;
    const TOKEN: &[&str] = &["token"];
    const TOKEN_FORCE: &[&str] = &["token", "force"];
    for (member, rust_name, abi_name, argument_names, throws) in [
        ("add", "add_1", "dom_token_list_add", TOKEN, true),
        ("remove", "remove_1", "dom_token_list_remove", TOKEN, true),
        ("toggle", "toggle", "dom_token_list_toggle", TOKEN, true),
        (
            "toggle",
            "toggle_with_force",
            "dom_token_list_toggle_with_force",
            TOKEN_FORCE,
            true,
        ),
        (
            "contains",
            "contains",
            "dom_token_list_contains",
            TOKEN,
            false,
        ),
    ] {
        select(
            Direct(TokenList),
            member,
            Method,
            Overrides {
                rust_name: Some(rust_name),
                abi_name: Some(abi_name),
                argument_names,
                arity: Some(argument_names.len()),
                throws,
                ..DEFAULT
            },
        )?;
    }

    select(
        Direct(Html),
        "hidden",
        Write,
        Overrides {
            abi_name: Some("dom_hidden"),
            argument_types: &[(0, Rust::Bool)],
            ..DEFAULT
        },
    )?;
    select(Direct(Input), "checked", Property, DEFAULT)?;
    select(Direct(Input), "value", Property, DEFAULT)?;
    select(
        Direct(Html),
        "focus",
        Method,
        Overrides {
            arity: Some(0),
            throws: true,
            ..DEFAULT
        },
    )?;
    // CSSOM View now returns a promise, which web-sys's `()` drops.
    for (rust_name, abi_name, arity, argument_types) in [
        ("scroll_into_view", "dom_scroll_into_view", 0, &[][..]),
        (
            "scroll_into_view_with_bool",
            "dom_scroll_into_view_with_bool",
            1,
            &[(0, Rust::Bool)][..],
        ),
        (
            "scroll_into_view_with_scroll_into_view_options",
            "dom_scroll_into_view_with_options",
            1,
            &[(0, Rust::Dictionary(&SCROLL_INTO_VIEW_OPTIONS))][..],
        ),
    ] {
        select(
            Direct(Element),
            "scrollIntoView",
            Method,
            Overrides {
                rust_name: Some(rust_name),
                abi_name: Some(abi_name),
                argument_types,
                arity: Some(arity),
                result: ResultPolicy::Discard,
                ..DEFAULT
            },
        )?;
    }
    select(KeyboardEvent, "key", Read, DEFAULT)?;
    select(Event, "preventDefault", Method, DEFAULT)?;
    select(Event, "stopPropagation", Method, DEFAULT)?;
    // `type` is a Rust keyword, so the wrapper is `type_` as in web-sys.
    select(
        Event,
        "type",
        Read,
        Overrides {
            rust_name: Some("type_"),
            abi_name: Some("dom_event_type"),
            ..DEFAULT
        },
    )?;
    for member in ["target", "currentTarget"] {
        select(
            Event,
            member,
            Read,
            Overrides {
                result: ResultPolicy::ElementTarget,
                ..DEFAULT
            },
        )?;
    }
    select(
        WindowLocation,
        "hash",
        Read,
        Overrides {
            throws: true,
            ..DEFAULT
        },
    )?;

    bindings.push(Binding::new(
        "text_eq",
        None,
        Scope::Free,
        vec![("left".into(), Rust::Str), ("right".into(), Rust::Str)],
        Rust::Bool,
        Plan::TextEq,
    ));
    bindings.extend(table::resolve_listener_pair(
        idl,
        "addEventListener",
        "removeEventListener",
        (&ADD_EVENT_LISTENER_OPTIONS, &EVENT_LISTENER_OPTIONS),
    )?);
    bindings.extend(table::resolve_timer_pair(
        idl,
        "setTimeout",
        "clearTimeout",
        "TimerHandler",
        (
            "set_timeout_with_callback_and_timeout_and_arguments_0",
            "clear_timeout_with_handle",
        ),
    )?);
    bindings.extend(table::resolve_timer_pair(
        idl,
        "requestAnimationFrame",
        "cancelAnimationFrame",
        "FrameRequestCallback",
        ("request_animation_frame", "cancel_animation_frame"),
    )?);
    Ok(bindings)
}
