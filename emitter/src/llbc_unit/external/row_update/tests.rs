use super::*;
use crate::llbc_unit::external::{RW, word};
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const ROOT: c::FunctionId = c::FunctionId(0);
const CREATE: c::FunctionId = c::FunctionId(1);
const UPDATE: c::FunctionId = c::FunctionId(2);
const CHILD: c::FunctionId = c::FunctionId(3);
const APP: c::RecordId = c::RecordId(0);
const TASK: c::RecordId = c::RecordId(1);
const ELEMENT: c::RecordId = c::RecordId(2);

fn emitted() -> String {
    let str_ty = c::Type::Str;
    let bool_ty = c::Type::Bool;
    let unit = c::Type::Unit;
    let signatures = [
        ("create", vec![str_ty], U32),
        ("setId", vec![U32, U32], unit),
        ("markup", vec![U32, str_ty], unit),
        ("attribute", vec![U32, str_ty, str_ty], unit),
        ("checked", vec![U32, bool_ty], unit),
        ("label", vec![U32, str_ty], unit),
        ("value", vec![U32, str_ty], unit),
        ("focus", vec![U32], unit),
        ("child", vec![U32, str_ty], U32),
    ];
    let mut capabilities: Vec<_> = signatures
        .iter()
        .map(|(name, parameters, result)| c::HostCapability {
            name: (*name).into(),
            parameters: parameters.clone(),
            result: *result,
        })
        .collect();
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let layout = Layout {
        element: ELEMENT,
        raw: 0,
        task: TASK,
        done: 1,
        title: 2,
    };
    let host_id = c::HostCapabilityId;
    let make = create(
        CreateRow {
            layout: &layout,
            id_field: 0,
            tag: "li",
            markup: "markup",
            create: host_id(0),
            set_id: host_id(1),
            set_markup: host_id(2),
        },
        &mut Effects {
            function: CREATE,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    );
    let update = update(
        &layout,
        Targets {
            attribute: host_id(3),
            checked: host_id(4),
            label: host_id(5),
            value: host_id(6),
            focus: host_id(7),
            child: CHILD,
        },
        Text {
            classes: ["", "completed", "editing", "completed editing"],
            class: "class",
            checked_selector: ".toggle",
            aria_label: "aria-label",
            label_selector: "label",
            edit_selector: ".edit",
        },
        &mut Effects {
            function: UPDATE,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    );
    let element = make.result;
    let child = c::Function {
        parameters: vec![element, str_ty],
        result: element,
        blocks: vec![c::Block {
            parameters: params(0, &[element, str_ty]),
            instructions: vec![
                element_raw(2, 0, 0),
                host(3, host_id(8), &[2, 1]),
                instruction(
                    4,
                    c::Operation::Record {
                        record: ELEMENT,
                        fields: vec![c::ValueId(3)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(c::ValueId(4)),
        }],
    };
    let input = c::Type::External(c::ExternalType::Record {
        record: APP,
        access: RW,
    });
    let task = c::Type::External(c::ExternalType::Record {
        record: TASK,
        access: RO,
    });
    let mut driver = Effects {
        function: ROOT,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    let capture = driver.add(
        "task",
        c::ExternalEffect::CaptureRecord {
            record: APP,
            field: 0,
            parent_access: RW,
            access: RO,
        },
        &[input],
        task,
    );
    let row_id = driver.add(
        "raw_id",
        c::ExternalEffect::ReadU32Field {
            record: TASK,
            field: 0,
            access: RO,
        },
        &[task],
        make.parameters[0],
    );
    let driver = c::Function {
        parameters: vec![input, U32],
        result: unit,
        blocks: vec![c::Block {
            parameters: params(0, &[input, U32]),
            instructions: vec![
                host(2, capture, &[0]),
                host(3, row_id, &[2]),
                call(4, CREATE, &[3]),
                word(5, 1),
                instruction(
                    6,
                    c::Operation::Compare {
                        ty: U32,
                        op: c::Comparison::Equal,
                        left: c::ValueId(1),
                        right: c::ValueId(5),
                    },
                ),
                call(7, UPDATE, &[4, 2, 6]),
            ],
            terminator: c::Terminator::Return(c::ValueId(7)),
        }],
    };
    let schema = |fields: &[(&str, c::Type)]| c::RecordLayout {
        fields: fields
            .iter()
            .map(|&(name, ty)| c::RecordField {
                name: name.into(),
                ty,
            })
            .collect(),
    };
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
    let validated = c::CompilationUnit::validate_with_external_hosts(
        vec![driver, make, update, child],
        vec![c::Export {
            name: "run".into(),
            function: ROOT,
        }],
        c::PointerWidth::Bits64,
        vec![
            schema(&[("task", c::Type::Record(TASK))]),
            schema(&[("id", U32), ("done", bool_ty), ("title", c::Type::String)]),
            schema(&[("raw", U32)]),
        ],
        vec![],
        capabilities,
        abi,
    )
    .unwrap();
    let shim =
        format!("data:text/javascript,{}", signatures.iter().map(|(name,_,_)|
        format!("export function {name}(...args){{return globalThis.dispatch({name:?}, args)}}\n")
    ).collect::<String>());
    let imports: Vec<_> = signatures
        .iter()
        .enumerate()
        .map(|(i, (name, _, _))| HostImport {
            capability: host_id(i),
            specifier: &shim,
            exported_name: name,
        })
        .collect();
    backend_js::lower_unit_with_external_targets(
        &validated,
        &imports,
        &[],
        None,
        CheckedExternalTargets {
            roots: &[ROOT],
            effects: &effects,
        },
    )
    .unwrap()
    .source()
    .to_owned()
}

#[test]
fn row_update_keeps_raw_host_failures_and_original_capture_order() {
    let script = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {run} = await import('data:text/javascript,' + encodeURIComponent(source));
        const effects = [];
        const invalidChecked = new TypeError('checked bool');
        const invalidId = new RangeError('checked ID');
        const invalidText = new TypeError('checked text');
        globalThis.dispatch = (name, args) => {
            effects.push([name, ...args]);
            if (name === 'create') return 4;
            if (name === 'child') return {'.toggle': 5, 'label': 6, '.edit': 7}[args[1]];
            if (name === 'setId' && typeof args[1] !== 'number') throw invalidId;
            if (name === 'checked' && typeof args[1] !== 'boolean') throw invalidChecked;
            if (name === 'attribute' && typeof args[2] !== 'string') throw invalidText;
        };
        function app({id = 33, forClass = 'true', check = false, title = 'original'} = {}) {
            let ids = 0, done = 0, titles = 0;
            return {task: {
                get id() {return ++ids <= 3 ? 0 : id;},
                get done() {
                    if (++done === 1) return false;
                    effects.push(['done',done]);
                    return done === 2 ? forClass : check;
                },
                get title() {
                    if (++titles === 1) return 'guard';
                    assert.equal(titles, 2);
                    effects.push(['title']);
                    return title;
                },
            }};
        }
        run(app(), 1);
        const creation = [['create','li'],['setId',4,33],['markup',4,'markup']];
        const row = [['done',2],['attribute',4,'class','completed editing'],['title'],
                     ['child',4,'.toggle'],['done',3],['checked',5,false],
                     ['attribute',5,'aria-label','original'],['child',4,'label'],['label',6,'original']];
        assert.deepEqual(effects.splice(0), [...creation, ...row,
                                             ['child',4,'.edit'],['value',7,'original'],['focus',7]]);
        run(app({forClass: false}), 0);
        const noEdit = row.map(effect => effect[1] === 4 && effect[2] === 'class'
            ? ['attribute',4,'class',''] : effect);
        assert.deepEqual(effects.splice(0), [...creation, ...noEdit]);
        assert.throws(() => run(app({check:'false'}), 1), error => error === invalidChecked);
        assert.deepEqual(effects.splice(0), [...creation,...row.slice(0,5),['checked',5,'false']]);
        assert.throws(() => run(app({title:17}), 1), error => error === invalidText);
        assert.deepEqual(effects.splice(0), [...creation,...row.slice(0,6),['attribute',5,'aria-label',17]]);
        assert.throws(() => run(app({id:'33'}), 1), error => error === invalidId);
        assert.deepEqual(effects, [['create','li'],['setId',4,'33']]);
    "#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "--eval", script])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(emitted().as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}
