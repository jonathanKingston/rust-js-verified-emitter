//! Standalone render root. Registration verifies the actual App but no
//! constructor, writer or event bodies are substituted into the fixture.
use super::{LoweredLlbc, Renderer, c, l};
use crate::{
    external_core::ApplyLayout,
    llbc_unit::{
        external::{self, Effects, RO, RW, call, host, params},
        record_traits,
    },
};

fn collect(unit: &mut LoweredLlbc<'_>, source: &l::Source, id: l::Id) -> c::RecordId {
    let declaration = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|d| d.def_id == id)
        .unwrap();
    assert!(
        declaration.item_meta.is_local
            && !declaration.item_meta.is_extern
            && declaration.src == "Normal"
            && declaration.generics.values().all(Vec::is_empty)
    );
    let l::RecordKind::Struct(fields) = serde_json::from_value(declaration.kind.clone()).unwrap();
    let fields = fields
        .into_iter()
        .map(|f| c::RecordField {
            name: f.name,
            ty: unit.records.ty(f.ty.get()).unwrap(),
        })
        .collect();
    let record = c::RecordId(unit.records.layouts.len());
    unit.records.layouts.push(c::RecordLayout { fields });
    assert!(unit.records.ids.insert(id, record).is_none());
    record
}

pub(super) fn emit(plan: &Renderer<'_>, mut unit: LoweredLlbc<'_>) -> String {
    let source = plan.original;
    let parent = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|d| d.def_id == plan.receiver)
        .unwrap();
    let listener =
        parent.kind["Struct"][2]["ty"]["Untagged"]["Adt"]["generics"]["types"][0]["Untagged"]["Adt"]
            ["id"]
            .as_u64()
            .unwrap() as usize;
    collect(&mut unit, source, listener);
    let app = collect(&mut unit, source, plan.receiver);
    record_traits::validate_trait_table(source, &unit.records).unwrap();
    let model = unit.records.ids[&plan.source.view.roles().model];
    let layout = ApplyLayout {
        app,
        model,
        model_field: plan.site.model_field,
        editing_field: plan.site.editing_field,
    };
    let input = c::Type::External(c::ExternalType::Record {
        record: app,
        access: RW,
    });
    unit.targets.external = Some(c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    });
    // Refuse late failures without leaving any effects or functions behind.
    let size = |u: &LoweredLlbc<'_>| {
        (
            u.functions.len(),
            u.capabilities.len(),
            u.targets.external.as_ref().unwrap().capabilities.len(),
        )
    };
    let baseline = size(&unit);
    let method = plan.source.header.filters.set_attribute_host;
    let signature = unit.records.host_signatures.remove(&method).unwrap();
    assert!(plan.append(&mut unit).is_err());
    assert_eq!(baseline, size(&unit));
    unit.records.host_signatures.insert(method, signature);
    let done = unit.calls.remove(&plan.consumers.done).unwrap();
    assert!(plan.append(&mut unit).is_err());
    assert_eq!(baseline, size(&unit));
    unit.calls.insert(plan.consumers.done, done);
    let signature = plan.append(&mut unit).unwrap();
    assert_eq!(
        signature.parameters,
        [layout.model_type(), layout.editing_type()]
    );
    let root = c::FunctionId(unit.functions.len());
    let mut effects = Effects {
        function: root,
        capabilities: &mut unit.capabilities,
        abi: unit.targets.external.as_mut().unwrap(),
    };
    effects.abi.roots.push(root);
    let share = effects.add(
        "share_fixture",
        c::ExternalEffect::ShareRecord { record: app },
        &[input],
        layout.app_type(),
    );
    let model = effects.add(
        "capture_fixture_model",
        c::ExternalEffect::CaptureRecord {
            record: app,
            field: layout.model_field,
            parent_access: RO,
            access: RO,
        },
        &[layout.app_type()],
        layout.model_type(),
    );
    let editing = effects.add(
        "capture_fixture_editing",
        c::ExternalEffect::ReadOptionalU32Field {
            record: app,
            field: layout.editing_field,
            access: RO,
        },
        &[layout.app_type()],
        layout.editing_type(),
    );
    unit.functions.push(c::Function {
        parameters: vec![input],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: params(0, &[input]),
            instructions: vec![
                host(1, share, &[0]),
                host(2, model, &[1]),
                host(3, editing, &[1]),
                call(4, signature.function, &[2, 3]),
            ],
            terminator: c::Terminator::Return(c::ValueId(4)),
        }],
    });
    external::render::tests::emit(unit, root, source.translated.pointer_width().unwrap())
}
