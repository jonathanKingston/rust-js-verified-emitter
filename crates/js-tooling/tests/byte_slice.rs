//! AST ownership/native JS controls only. View shape/token relation are caller facts.
use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt};
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn run(source: &str, checks: &str) {
    let mut child=Command::new("node").args(["--input-type=module","--eval",&format!("import assert from'node:assert/strict';let source='';for await(const chunk of process.stdin)source+=chunk;const m=await import('data:text/javascript,'+encodeURIComponent(source));{checks}")]).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
fn module() -> js_tooling::GeneratedModule {
    let mut m = ModuleBuilder::new();
    let mut functions = vec![];
    let mut exports = vec![];
    for name in ["length", "read", "rawRead", "index", "afterRead"] {
        let entry = m.symbol(name).unwrap();
        let slice = m.symbol("Uint8Array").unwrap();
        let source = m.symbol("Number").unwrap();
        let rhs = m.symbol("rhs").unwrap();
        let token = m.numeric_index("index").unwrap();
        let result = m.symbol("result").unwrap();
        let mut params = vec![slice.clone()];
        let mut body = vec![];
        if name != "rawRead" && name != "index" {
            body.push(Stmt::check_byte_slice(&slice));
        }
        if name == "length" {
            body.push(Stmt::return_(Expr::byte_slice_length(&slice)));
        } else {
            params.push(source.clone());
            body.push(Stmt::checked_byte_index(
                &token,
                &slice,
                Expr::call(Expr::local(&source), vec![]),
            ));
            if name == "index" {
                body.push(Stmt::return_(Expr::index_value(&token)));
            } else if name == "afterRead" {
                params.push(rhs.clone());
                body.push(Stmt::constant(&result, Expr::indexed_read(&slice, &token)));
                body.push(Stmt::expression(Expr::call(Expr::local(&rhs), vec![])));
                body.push(Stmt::return_(Expr::local(&result)));
            } else {
                body.push(Stmt::return_(Expr::indexed_read(&slice, &token)));
            }
        }
        functions.push(Stmt::function(&entry, params, body));
        exports.push((name.into(), entry));
    }
    m.finish(functions, exports).unwrap()
}
#[test]
fn exact_p_guard_and_view_identity_preserve_ordinary_property_policy() {
    let module = module();
    assert_eq!(
        module.scopes().unresolved,
        vec!["Error", "Number", "TypeError", "Uint8Array"]
    );
    run(
        module.source(),
        r#"
 const view=new Uint8Array([7,11,19]).subarray(1);assert.equal(m.length(view),2);assert.equal(m.read(view,()=>0),11);view[0]=23;assert.equal(m.read(view,()=>0),23);assert.equal(m.length(Buffer.from([3,4])),2);
 let touched=0;const hostile={[Symbol.toPrimitive](){touched++;return 1;},get length(){touched++;return 0;}};
 for(const input of [hostile,[],new ArrayBuffer(1),new DataView(new ArrayBuffer(1)),new Uint8ClampedArray(1),'x',undefined])assert.throws(()=>m.length(input),e=>e.constructor===TypeError&&e.message==='Expected a Rust byte slice');assert.equal(touched,0);
 const proxy=new Proxy(new Uint8Array(1),{});assert.throws(()=>m.length(proxy),e=>e.constructor===TypeError&&e.message!=='Expected a Rust byte slice');
 const prototypeOnly=Object.create(Uint8Array.prototype);Object.defineProperty(prototypeOnly,'length',{value:0});assert.equal(m.length(prototypeOnly),0);assert.throws(()=>m.read(prototypeOnly,()=>0),e=>e.message==='Rust panic');
 const detached=new Uint8Array([1]);structuredClone(detached.buffer,{transfer:[detached.buffer]});assert.equal(m.length(detached),0);assert.throws(()=>m.read(detached,()=>0),e=>e.message==='Rust panic');
 if(typeof SharedArrayBuffer==='function')assert.equal(m.read(new Uint8Array(new SharedArrayBuffer(1)),()=>0),0);
 const buffer=new ArrayBuffer(4,{maxByteLength:8});if(typeof buffer.resize==='function'){const resizing=new Uint8Array(buffer);assert.equal(m.length(resizing),4);buffer.resize(2);assert.equal(m.length(resizing),2);assert.throws(()=>m.read(resizing,()=>{buffer.resize(1);return 1;}),e=>e.message==='Rust panic');}
 const oversized=Object.create(Uint8Array.prototype);Object.defineProperty(oversized,'length',{value:4294967296});assert.throws(()=>m.length(oversized),e=>e.constructor===TypeError&&e.message==='Expected a Rust byte slice');
 "#,
    );
}
#[test]
fn full_width_bounds_precede_conversion_and_read_without_coercion() {
    run(
        module().source(),
        r#"
 let reads=0,lengths=0,coercions=0;const target=new Proxy({length:3},{get(t,p){if(p==='length'){lengths++;return 3;}reads++;return 17;}});const hostile={[Symbol.toPrimitive](){coercions++;return 1;}};const panic=e=>e.constructor===Error&&e.message==='Rust panic';
 for(const index of ['constructor',Symbol('index'),hostile,NaN,Infinity,-1,0.5]){lengths=0;assert.throws(()=>m.rawRead(target,()=>index),panic);assert.equal(lengths,0);}assert.equal(coercions,0);assert.equal(reads,0);
 const original=Number,converted=[];function tracked(v){converted.push(v);return original(v);}tracked.isInteger=original.isInteger;globalThis.Number=tracked;
 try{for(const index of [3,4294967295,4294967296,18446744073709551615n,2n**128n,-1n])assert.throws(()=>m.rawRead(target,()=>index),panic);assert.equal(converted.length,0);assert.equal(reads,0);assert.equal(m.rawRead(target,()=>1n),17);assert.deepEqual(converted,[1n]);assert.equal(reads,1);}finally{globalThis.Number=original;}
 assert(Object.is(m.index({length:3},()=>-0),-0));assert.equal(m.index({length:4294967295},()=>4294967294n),4294967294);assert.throws(()=>m.index({length:4294967295},()=>4294967295n),panic);assert.throws(()=>m.index({length:0},()=>0),panic);
 "#,
    );
}
#[test]
fn source_read_and_rhs_order_is_explicit_and_each_source_is_evaluated_once() {
    run(
        module().source(),
        r#"
 const events=[];const view=new Proxy(new Uint8Array([5]),{get(t,p){events.push(String(p));if(p==='length')return 1;if(p==='0')return 5;return Reflect.get(t,p);}});assert.equal(m.afterRead(view,()=>{events.push('source');return 0n;},()=>events.push('rhs')),5);assert.deepEqual(events,['length','source','length','0','rhs']);
 events.length=0;assert.throws(()=>m.afterRead(view,()=>{events.push('source');return 1;},()=>events.push('rhs')),e=>e.message==='Rust panic');assert.deepEqual(events,['length','source','length']);
 const marker=new Error('source');events.length=0;assert.throws(()=>m.afterRead(view,()=>{throw marker;},()=>events.push('rhs')),e=>e===marker);assert.deepEqual(events,['length']);
 "#,
    );
}
#[test]
fn byte_slice_symbols_and_checked_tokens_keep_owner_scope_and_duplicate_rules() {
    let mut m = ModuleBuilder::new();
    let mut foreign = ModuleBuilder::new();
    let foreign_slice = foreign.symbol("slice").unwrap();
    let entry = m.symbol("entry").unwrap();
    assert!(matches!(
        m.finish(
            vec![Stmt::function(
                &entry,
                vec![],
                vec![Stmt::return_(Expr::byte_slice_length(&foreign_slice))]
            )],
            vec![]
        ),
        Err(BuildError::ForeignSymbol)
    ));
    let mut m = ModuleBuilder::new();
    let entry = m.symbol("entry").unwrap();
    let slice = m.symbol("slice").unwrap();
    let token = m.numeric_index("index").unwrap();
    let source = Expr::number(0).unwrap();
    assert!(matches!(
        m.finish(
            vec![Stmt::function(
                &entry,
                vec![slice.clone()],
                vec![
                    Stmt::checked_byte_index(&token, &slice, source.clone()),
                    Stmt::checked_byte_index(&token, &slice, source)
                ]
            )],
            vec![]
        ),
        Err(BuildError::DuplicateBinding(_))
    ));
    let mut m = ModuleBuilder::new();
    let entry = m.symbol("entry").unwrap();
    let slice = m.symbol("slice").unwrap();
    let token = m.numeric_index("index").unwrap();
    assert!(matches!(
        m.finish(
            vec![Stmt::function(
                &entry,
                vec![slice.clone()],
                vec![
                    Stmt::if_else(
                        Expr::boolean(true),
                        vec![Stmt::checked_byte_index(
                            &token,
                            &slice,
                            Expr::number(0).unwrap()
                        )],
                        vec![]
                    ),
                    Stmt::return_(Expr::indexed_read(&slice, &token))
                ]
            )],
            vec![]
        ),
        Err(BuildError::OutOfScope(_))
    ));
}
