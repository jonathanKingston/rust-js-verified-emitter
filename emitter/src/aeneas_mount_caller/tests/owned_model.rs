use super::super::first_render::{check_no_save, check_scalar_scope};
use super::*;
use crate::aeneas_restore_prefix::check_storage;

pub(super) fn refuse_forged_ownership(
    unit: &c::CompilationUnit,
    mount: c::FunctionId,
    storage: c::FunctionId,
    roles: &MountRoles,
) {
    let mut funcs: Vec<_> = unit.functions().iter().map(|f| f.ir().clone()).collect();
    let caps = unit.host_capabilities();
    let mut aliased = caps.to_vec();
    aliased
        .iter_mut()
        .find(|cap| cap.name == "dom_hash")
        .unwrap()
        .parameters
        .push(c::Type::Record(roles.model));
    assert_eq!(
        check_scalar_scope(
            &funcs,
            &aliased,
            roles.route,
            &["dom_hash".into(), "dom_text_eq".into()]
        ),
        Err("pre-render host would carry an owned or external alias")
    );
    let element = unit.records()[roles.model.0]
        .fields
        .iter()
        .find_map(|field| match (&*field.name, field.ty) {
            ("tasks", c::Type::Vector(element)) => Some(element),
            _ => None,
        })
        .unwrap();
    let mut aliased = caps.to_vec();
    let input = aliased
        .iter_mut()
        .find(|cap| cap.name == "dom_read_json")
        .unwrap();
    input.result = c::Type::Vector(element);
    assert_eq!(
        check_storage(
            &funcs[storage.0..mount.0],
            &aliased,
            unit.records(),
            storage,
            roles.model,
        ),
        Err("storage host would carry owned model storage")
    );

    let route = &funcs[roles.route.0];
    let c::Operation::Call { function, .. } = route
        .blocks
        .last()
        .unwrap()
        .instructions
        .last()
        .unwrap()
        .operation
    else {
        panic!("expected the original filter update");
    };
    let fields = &mut funcs[function.0].blocks[0].instructions;
    let c::Operation::RecordField { field: 0, .. } = fields[0].operation else {
        panic!("expected the original task vector projection");
    };
    fields[0].operation = c::Operation::VectorEmpty(element);
    assert_eq!(
        check_scalar_scope(
            &funcs,
            caps,
            roles.route,
            &["dom_hash".into(), "dom_text_eq".into()]
        ),
        Err("route or install changes owned model storage")
    );

    let c::Terminator::Branch { yes, no, .. } = &mut funcs[roles.apply.0].blocks[0].terminator
    else {
        panic!("expected the original apply conditional");
    };
    no.target = yes.target;
    assert_eq!(
        check_no_save(&funcs, roles.apply, roles.model, None),
        Err("mount apply(false) must pass the original App model directly to first view")
    );
}
