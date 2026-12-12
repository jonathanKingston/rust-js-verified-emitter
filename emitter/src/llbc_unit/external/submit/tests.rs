use super::*;
use crate::llbc_host_capabilities;
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    fs,
    io::Write,
    process::{Command, Stdio},
};

const ROOT: c::FunctionId = c::FunctionId(0);
const SUBMIT: c::FunctionId = c::FunctionId(1);
const REQUIRED: c::FunctionId = c::FunctionId(2);
const MODEL_APPEND: c::FunctionId = c::FunctionId(3);
const APPLY: c::FunctionId = c::FunctionId(4);

const APP: c::RecordId = c::RecordId(0);
const MODEL: c::RecordId = c::RecordId(1);
const TASK: c::RecordId = c::RecordId(2);
const EVENT: c::RecordId = c::RecordId(3);
const ELEMENT: c::RecordId = c::RecordId(4);
const LISTENER: c::RecordId = c::RecordId(5);

const PREVENT: c::HostCapabilityId = c::HostCapabilityId(0);
const VALUE: c::HostCapabilityId = c::HostCapabilityId(1);
const CLEAR: c::HostCapabilityId = c::HostCapabilityId(2);
const FIND: c::HostCapabilityId = c::HostCapabilityId(3);
const OBSERVE_APPLY: c::HostCapabilityId = c::HostCapabilityId(4);

const APP_RW: c::Type = c::Type::External(c::ExternalType::Record {
    record: APP,
    access: RW,
});
const APP_RO: c::Type = c::Type::External(c::ExternalType::Record {
    record: APP,
    access: RO,
});
const MODEL_RO: c::Type = c::Type::External(c::ExternalType::Record {
    record: MODEL,
    access: RO,
});

fn original(source: &l::Source, id: l::Id) -> &l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.def_id == id)
        .unwrap()
}

fn checked(source: &l::Source, bindings: &[u8]) -> Checked {
    let approved = llbc_host_capabilities::resolve(source, bindings).unwrap();
    let records = RecordContext {
        host_regions: approved
            .into_iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        owned_text: crate::scalar_core::owned_text::Intrinsics::identify(source).unwrap(),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|glob| (glob.def_id, glob))
            .collect(),
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    };
    let input = Authority {
        callee: original(source, 103),
        app: 17,
        event: 7,
        model_field: 0,
        prevent: original(source, 75),
        required: original(source, 128),
        read_value: original(source, 68),
        model_update: original(source, 114),
        clear: original(source, 69),
        apply: original(source, 100),
        selector: ".new-todo",
    };
    Checked::verify(source, &records, input).unwrap()
}

fn call(id: usize, function: c::FunctionId, args: &[usize]) -> c::Instruction {
    instruction(
        id,
        c::Operation::Call {
            function,
            arguments: args.iter().copied().map(c::ValueId).collect(),
        },
    )
}

fn driver() -> c::Function {
    let v = c::ValueId;
    c::Function {
        parameters: vec![APP_RW, U32],
        result: UNIT,
        blocks: vec![c::Block {
            parameters: vec![(v(0), APP_RW), (v(1), U32)],
            instructions: vec![
                instruction(
                    2,
                    c::Operation::Record {
                        record: EVENT,
                        fields: vec![v(1)],
                    },
                ),
                call(3, SUBMIT, &[0, 2]),
            ],
            terminator: c::Terminator::Return(v(3)),
        }],
    }
}

// The fixture closes the two local calls through their exact typed signatures.
// It observes the original App after clear, leaving rendering and persistence
// to the separate integration of the actual apply dependency.
fn required() -> c::Function {
    let v = c::ValueId;
    c::Function {
        parameters: vec![TEXT],
        result: c::Type::Record(ELEMENT),
        blocks: vec![c::Block {
            parameters: vec![(v(0), TEXT)],
            instructions: vec![
                host(1, FIND, &[0]),
                instruction(
                    2,
                    c::Operation::Record {
                        record: ELEMENT,
                        fields: vec![v(1)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(v(2)),
        }],
    }
}

fn apply(effects: &mut Effects<'_>) -> c::Function {
    let model = effects.add(
        "capture_apply_model",
        c::ExternalEffect::CaptureRecord {
            record: APP,
            field: 0,
            parent_access: RO,
            access: RO,
        },
        &[APP_RO],
        MODEL_RO,
    );
    let read = effects.add(
        "observe_apply_id",
        c::ExternalEffect::CallU32Field {
            record: MODEL,
            field: 1,
            checked_host: OBSERVE_APPLY,
        },
        &[MODEL_RO],
        UNIT,
    );
    let v = c::ValueId;
    c::Function {
        parameters: vec![APP_RO, BOOL],
        result: UNIT,
        blocks: vec![
            c::Block {
                parameters: vec![(v(0), APP_RO), (v(1), BOOL)],
                instructions: vec![],
                terminator: c::Terminator::Branch {
                    condition: v(1),
                    yes: edge(1, &[0]),
                    no: edge(2, &[]),
                },
            },
            c::Block {
                parameters: vec![(v(2), APP_RO)],
                instructions: vec![host(3, model, &[2]), host(4, read, &[3])],
                terminator: c::Terminator::Return(v(4)),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![],
                terminator: c::Terminator::Trap(c::Trap::Explicit),
            },
        ],
    }
}

fn fields() -> Vec<c::RecordLayout> {
    let layout = |fields: &[(&str, c::Type)]| c::RecordLayout {
        fields: fields
            .iter()
            .map(|(name, ty)| c::RecordField {
                name: (*name).into(),
                ty: *ty,
            })
            .collect(),
    };
    let vector = |record| c::Type::Vector(c::VectorElement::Record(record));
    vec![
        layout(&[
            ("model", c::Type::Record(MODEL)),
            (
                "editing",
                c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
            ),
            ("listeners", vector(LISTENER)),
        ]),
        layout(&[
            ("tasks", vector(TASK)),
            ("next_id", U32),
            ("filter", c::Type::Enum(c::EnumId(0))),
        ]),
        layout(&[("id", U32), ("done", BOOL), ("title", OWNED_TEXT)]),
        layout(&[("raw", U32)]),
        layout(&[("raw", U32)]),
        layout(&[("raw", U32)]),
    ]
}

fn program(checked: &Checked, profile: c::PointerWidth) -> c::CompilationUnit {
    let mut caps = [
        (checked.prevent.symbol.as_str(), vec![U32], UNIT),
        (checked.value.symbol.as_str(), vec![U32], OWNED_TEXT),
        (checked.clear.symbol.as_str(), vec![U32, TEXT], UNIT),
        ("find_field", vec![TEXT], U32),
        ("observe_apply", vec![U32], UNIT),
    ]
    .into_iter()
    .map(|(name, parameters, result)| c::HostCapability {
        name: name.into(),
        parameters,
        result,
    })
    .collect::<Vec<_>>();
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let types = BTreeMap::from([
        (checked.app, APP),
        (checked.model, MODEL),
        (checked.event, EVENT),
        (checked.element, ELEMENT),
    ]);
    let ordinary = BTreeMap::from([
        (checked.prevent.declaration, PREVENT),
        (checked.value.declaration, VALUE),
        (checked.clear.declaration, CLEAR),
    ]);
    let callees = BTreeMap::from([
        (checked.source.required.function, REQUIRED),
        (checked.source.append_callee, MODEL_APPEND),
        (checked.source.apply.function, APPLY),
    ]);
    let mut effects = Effects {
        function: SUBMIT,
        capabilities: &mut caps,
        abi: &mut abi,
    };
    let mut forged = ordinary.clone();
    forged.insert(checked.prevent.declaration, OBSERVE_APPLY);
    assert_eq!(
        lower(checked, &types, &forged, &callees, &mut effects)
            .err()
            .as_deref(),
        Some("Submit checked host binding signature or identity mismatch")
    );
    assert!(lower(checked, &types, &ordinary, &BTreeMap::new(), &mut effects).is_err());
    assert!(effects.abi.capabilities.is_empty());
    let submit = lower(checked, &types, &ordinary, &callees, &mut effects).unwrap();
    assert_eq!(effects.abi.capabilities.len(), 2);
    assert!(matches!(
        effects.abi.capabilities[0].effect,
        c::ExternalEffect::CaptureRecord {
            record: APP,
            field: 0,
            parent_access: RW,
            access: RW
        }
    ));
    assert!(matches!(
        effects.abi.capabilities[1].effect,
        c::ExternalEffect::ShareRecord { record: APP }
    ));
    assert!(matches!(
        &submit.blocks[0].instructions[5..9],
        [
            c::Instruction { operation:c::Operation::HostCall {capability:VALUE,..},.. },
            c::Instruction { operation:c::Operation::HostCall {capability,..},.. },
            c::Instruction { operation:c::Operation::StringAsStr(_),.. },
            c::Instruction { operation:c::Operation::Call {function:MODEL_APPEND,..},.. },
        ] if *capability == effects.abi.capabilities[0].id
    ));
    let append = super::super::model_append::lower(
        &checked.source.append,
        MODEL,
        TASK,
        &mut Effects {
            function: MODEL_APPEND,
            capabilities: &mut caps,
            abi: &mut abi,
        },
    );
    let apply = apply(&mut Effects {
        function: APPLY,
        capabilities: &mut caps,
        abi: &mut abi,
    });
    c::CompilationUnit::validate_with_external_hosts(
        vec![driver(), submit, required(), append, apply],
        vec![c::Export {
            name: "submit".into(),
            function: ROOT,
        }],
        profile,
        fields(),
        vec![c::EnumLayout {
            discriminants: vec![0, 1, 2],
        }],
        caps,
        abi,
    )
    .unwrap()
}

fn generated(unit: &c::CompilationUnit) -> String {
    let symbols = unit.host_capabilities()[..5]
        .iter()
        .map(|cap| cap.name.as_str())
        .collect::<Vec<_>>();
    let modules = symbols.iter().map(|symbol| format!(
        "data:text/javascript,export const {symbol}=(...args)=>globalThis.submitHost('{symbol}',args)"
    )).collect::<Vec<_>>();
    let imports = symbols
        .iter()
        .zip(&modules)
        .enumerate()
        .map(|(id, (name, specifier))| HostImport {
            capability: c::HostCapabilityId(id),
            specifier,
            exported_name: name,
        })
        .collect::<Vec<_>>();
    let effects = unit
        .external_abi()
        .unwrap()
        .capabilities
        .iter()
        .map(|cap| cap.id)
        .collect::<Vec<_>>();
    backend_js::lower_unit_with_external_targets(
        unit,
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

fn compare(code: &str) {
    let script = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {submit}=await import('data:text/javascript,'+encodeURIComponent(source));

        const max = 4294967295;
        const original = Object.freeze({kind:'original exception'});
        const input = ' \u0085 e\u0301\0🦀 \n';
        const whiteSpace = /^[\u0009-\u000d\u0020\u0085\u00a0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000]+|[\u0009-\u000d\u0020\u0085\u00a0\u1680\u2000-\u200a\u2028\u2029\u202f\u205f\u3000]+$/g;
        const scenarios = {
            regular:{},
            blank:{title:' \u0085 \u3000'},
            max:{max:true},
            preventThrows:{fail:'dom_prevent_default'},
            queryThrows:{fail:'find_field'},
            valueThrows:{fail:'dom_value',replace:{dom_value:'b'}},
            appCaptureThrows:{fail:'model:1'},
            vectorReadThrows:{fail:'tasks:a'},
            appendThrows:{fail:'push:a'},
            incrementWriteThrows:{fail:'set:a'},
            overflowAfterAppend:{overflow:true},
            clearThrows:{fail:'dom_set_value',replace:{dom_set_value:'f'}},
            applyThrows:{fail:'observe_apply'},
            applyCaptureThrows:{fail:'model:2'},
            replacement:{
                replace:{
                    dom_prevent_default:'b', find_field:'c', dom_value:'d',
                    'tasks:d':'e', dom_set_value:'f',
                },
            },
        };

        function execute(run, settings) {
            const seen=[];
            const entries = {};
            let current='a';
            let modelReads=0;
            let text=settings.title??input;
            function effect(name,...arguments_) {
                seen.push([name,...arguments_]);
                current=settings.replace?.[name]??current;
                if(settings.fail===name) throw original;
            }
            for (const name of ['a','b','c','d','e','f']) {
                const tasks=[];
                const cell = {next:settings.max?max:1};
                Object.defineProperty(tasks,'push',{
                    value(task) {
                        effect('push:'+name,task);
                        if(settings.overflow) cell.next=max;
                        return Array.prototype.push.call(this,task);
                    },
                });
                const model = {
                    get tasks() {effect('tasks:'+name);return tasks},
                    get next_id() {effect('read:'+name);return cell.next},
                    set next_id(value) {effect('set:'+name,value);cell.next=value},
                    filter:0,
                };
                entries[name]={model,cell,tasks};
            }
            // The validated test root enters with ordinary data. Its first host
            // call installs the getters so the arm's captures, rather than the
            // public guard's schema reads, are the operation under comparison.
            const app = {model:{tasks:[],next_id:1,filter:0},editing:null,listeners:[]};
            if (settings.guard) {
                Object.defineProperty(app,'model',{
                    get(){effect('guard_model');return entries.a.model},
                });
            }
            if (settings.badRoot) app.model = null;
            const hosts = {
                dom_prevent_default(handle){
                    Object.defineProperty(app,'model',{
                        get(){effect('model:'+(++modelReads),current);return entries[current].model},
                    });
                    effect('dom_prevent_default',handle);
                },
                find_field(selector){effect('find_field',selector);return 43},
                dom_value(handle){effect('dom_value',handle);return text},
                dom_set_value(handle,value){effect('dom_set_value',handle,value);text=value},
                observe_apply(id){effect('observe_apply',id)},
            };
            globalThis.submitHost=(name,args)=>hosts[name](...args);
            let error=null;
            try {assert.equal(run(app,17),undefined)}
            catch(caught){error=caught===original?'original':String(caught)}
            return {
                error,current,text,seen,
                states:Object.fromEntries(Object.entries(entries).map(([name,state])=>
                    [name,{next:state.cell.next,tasks:[...state.tasks]}])),
            };
        }

        function reference(app, event) {
            const call = (name,...args)=>globalThis.submitHost(name,args);
            call('dom_prevent_default',event);
            const field=call('find_field','.new-todo');
            const title=call('dom_value',field);
            const model=app.model;
            const trimmed=title.replace(whiteSpace,'');
            if(trimmed.length===0 || model.next_id===max) return;
            const id=model.next_id;
            model.tasks.push({id,done:false,title:trimmed});
            const next=model.next_id+1;
            if(next>max) throw new Error('Rust panic');
            model.next_id=next;
            call('dom_set_value',field,'');
            call('observe_apply',app.model.next_id);
        }

        for(const [name, settings] of Object.entries(scenarios)){
            const expected=execute(reference,settings);
            assert.deepEqual(execute(submit,settings),expected,name);
            if(settings.fail) assert.equal(expected.error,'original',name);
        }
        const rootThrow=execute(submit,{guard:true,fail:'guard_model'});
        assert.equal(rootThrow.error,'original');
        assert.deepEqual(rootThrow.seen,[['guard_model']]);
        const malformed=execute(submit,{badRoot:true});
        assert.equal(malformed.error,'TypeError: Invalid Rust value');
        assert.deepEqual(malformed.seen,[]);

        const replaced = execute(submit,scenarios.replacement);
        assert.deepEqual(replaced.states.d.tasks,[{id:1,done:false,title:'e\u0301\0🦀'}]);
        assert.equal(replaced.states.d.next,2);
        assert.equal(replaced.current,'f');
        assert.deepEqual(replaced.seen.slice(-3),[['model:2','f'],['read:f'],['observe_apply',1]]);
        const partial=execute(submit,scenarios.incrementWriteThrows);
        assert.equal(partial.states.a.tasks.length,1);
        assert.equal(partial.states.a.next,1);
        assert(!partial.seen.some(([name])=>name==='dom_set_value'||name==='observe_apply'));
        const overflow=execute(submit,scenarios.overflowAfterAppend);
        assert.equal(overflow.error,'Error: Rust panic');
        assert.equal(overflow.states.a.tasks.length,1);
        assert.equal(overflow.states.a.next,max);
    "#;
    let mut node = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin
        .take()
        .unwrap()
        .write_all(code.as_bytes())
        .unwrap();
    let result = node.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
#[ignore = "requires the unchanged TodoMVC LLBC and approved bindings"]
fn unchanged_submit_source_runs_its_checked_effect_schedule() {
    let source: l::Source = serde_json::from_slice(
        &fs::read(std::env::var_os("LLBC_SUBMIT_RESERVATION_ACTUAL").unwrap()).unwrap(),
    )
    .unwrap();
    let bindings = fs::read(std::env::var_os("LLBC_SUBMIT_BINDINGS_ACTUAL").unwrap()).unwrap();
    let checked = checked(&source, &bindings);
    let unit = program(&checked, source.translated.pointer_width().unwrap());
    let output = generated(&unit);
    assert_eq!(output, generated(&unit));
    compare(&output);
}

pub(in crate::llbc_unit::external) fn revised_source_and_captures() {
    use crate::llbc_unit::{external::Registered, registration, source_records};
    let read = |name: &str| fs::read(std::env::var_os(name).unwrap()).unwrap();
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let bindings = read("LLBC_REVISED_TODO_HOSTS");
    let approved = llbc_host_capabilities::resolve(&source, &bindings).unwrap();
    let profile = source.translated.pointer_width().unwrap();
    let records = source_records(&source, profile, &approved, true).unwrap();
    let root = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|f| f.item_meta.name.last().and_then(l::PathPart::ident) == Some("mount"))
        .unwrap();
    let plan = registration::check(&source, root, &records, &bindings).unwrap();
    let group = Registered::check(&source, &plan, &records, &approved).unwrap();
    let unit = program(&group.arms.submit.checked, profile);
    let output = generated(&unit);
    assert_eq!(output, generated(&unit));
    compare(&output);
}
