//! Builder/token and native JS checks only, not Core/source array admission.
use js_tooling::{BuildError, Expr, GeneratedModule, ModuleBuilder, Stmt};
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn number(n: u64) -> Expr {
    Expr::number(n).unwrap()
}
fn run(source: &str, checks: &str) {
    let script = format!(
        "import assert from'node:assert/strict';let source='';for await(const chunk of process.stdin)source+=chunk;const m=await import('data:text/javascript,'+encodeURIComponent(source));{checks}"
    );
    let mut child = Command::new("node")
        .args(["--input-type=module", "--eval", &script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
fn module(compact: bool) -> GeneratedModule {
    let mut m = if compact {
        ModuleBuilder::with_short_names()
    } else {
        ModuleBuilder::new()
    };
    let check = if compact {
        Stmt::compact_checked_index
    } else {
        Stmt::checked_index
    };
    let mut functions = vec![];
    let mut exports = vec![];
    for (name, bound, write, inspect) in [
        ("read", 3, false, false),
        ("write", 3, true, false),
        ("inspect", 3, false, true),
        ("empty", 0, false, false),
        ("wide", u32::MAX, false, false),
    ] {
        let entry = m.symbol(name).unwrap();
        let array = m.symbol("array").unwrap();
        let source = m.symbol("source").unwrap();
        let rhs = m.symbol("rhs").unwrap();
        let index = m.numeric_index("index").unwrap();
        let mut body = vec![check(
            &index,
            Expr::call(Expr::local(&source), vec![]),
            bound,
        )];
        if write {
            body.push(Stmt::indexed_write(
                &array,
                &index,
                Expr::call(Expr::local(&rhs), vec![]),
            ));
            body.push(Stmt::return_(Expr::unit()));
        } else {
            body.push(Stmt::return_(if inspect {
                Expr::index_value(&index)
            } else {
                Expr::indexed_read(&array, &index)
            }));
        }
        let mut parameters = vec![array, source];
        if write {
            parameters.push(rhs);
        }
        functions.push(Stmt::function(&entry, parameters, body));
        exports.push((name.into(), entry));
    }
    // The target really is a const local: checked property writes never rebind it.
    let entry = m.symbol("constantTarget").unwrap();
    let source = m.symbol("source").unwrap();
    let rhs = m.symbol("rhs").unwrap();
    let array = m.symbol("array").unwrap();
    let index = m.numeric_index("index").unwrap();
    functions.push(Stmt::function(
        &entry,
        vec![source.clone(), rhs.clone()],
        vec![
            Stmt::constant(
                &array,
                Expr::record(vec![number(10), number(20), number(30)]),
            ),
            check(&index, Expr::call(Expr::local(&source), vec![]), 3),
            Stmt::indexed_write(&array, &index, Expr::call(Expr::local(&rhs), vec![])),
            Stmt::return_(Expr::local(&array)),
        ],
    ));
    exports.push(("constantTarget".into(), entry));
    m.finish(functions, exports).unwrap()
}
#[test]
fn strict_indices_reject_without_coercion_conversion_or_target_access() {
    for compact in [false, true] {
        let generated = module(compact);
        assert_eq!(generated.scopes().unresolved, vec!["Error", "Number"]);
        run(
            generated.source(),
            r#"
  const panic=action=>assert.throws(action,e=>e.constructor===Error&&e.message==='Rust panic');
  let reads=0,writes=0,coercions=0,sources=0,rhs=0;
  const target=new Proxy([10,20,30],{get(t,key){reads++;return Reflect.get(t,key)},set(t,key,value){writes++;return Reflect.set(t,key,value)}});
  const hostile={[Symbol.toPrimitive](){coercions++;return 0},valueOf(){coercions++;return 0}};
  const invalid=['constructor','__proto__','0','0];globalThis.pwned=1;//',Symbol(),hostile,Object(0),Object(0n),null,undefined,true,{},[],NaN,Infinity,-Infinity,-1,0.5,Number.MIN_VALUE,3,4294967295,2**53,Number.MAX_VALUE,-1n,-(1n<<1024n),3n,1n<<32n,1n<<53n,1n<<64n,1n<<128n,1n<<1024n];
  const original=globalThis.Number;const conversions=[];
  function tracked(value){conversions.push(value);return original(value)}tracked.isInteger=original.isInteger;
  globalThis.Number=tracked;
  try{
   for(const value of invalid){
    panic(()=>m.read(target,()=>{sources++;return value}));
    panic(()=>m.write(target,()=>{sources++;return value},()=>{rhs++;return 99}));
   }
   assert.equal(conversions.length,0,'rejected BigInts must not convert');
   assert.equal(reads,0);assert.equal(writes,0);assert.equal(rhs,0);assert.equal(coercions,0);assert.equal(sources,2*invalid.length);
   for(const value of [0,-0,0n,1,1n,-1,-1n,'constructor',NaN,1n<<128n])panic(()=>m.empty(target,()=>value));
   assert.equal(conversions.length,0,'empty bound cannot convert');assert.equal(reads,0);
   assert.equal(m.read(target,()=>2n),30);assert.deepEqual(conversions,[2n]);assert.equal(reads,1);
   assert.equal(m.inspect(null,()=>0n),0);assert.deepEqual(conversions,[2n,0n]);
   assert(Object.is(m.inspect(null,()=>-0),-0));assert.deepEqual(conversions,[2n,0n]);
   const keys=[];const large=new Proxy({},{get(t,key){keys.push(key);return key}});
   assert.equal(m.wide(large,()=>4294967294n),'4294967294');assert.equal(conversions.at(-1),4294967294n);
   panic(()=>m.wide(large,()=>4294967295n));assert.deepEqual(keys,['4294967294']);
  }finally{globalThis.Number=original}
  assert.equal(globalThis.Number,original);assert.equal(globalThis.pwned,undefined);
 "#,
        );
    }
}
#[test]
fn source_rhs_and_property_effects_execute_once_in_order() {
    for compact in [false, true] {
        let generated = module(compact);
        run(
            generated.source(),
            r#"
  const panic=action=>assert.throws(action,e=>e.constructor===Error&&e.message==='Rust panic');
  const events=[];const backing=[10,20,30];
  const target=new Proxy(backing,{get(t,key){events.push('get:'+key);return Reflect.get(t,key)},set(t,key,value){events.push('set:'+key);return Reflect.set(t,key,value)}});
  assert.equal(m.write(target,()=>{events.push('source');return 1n},()=>{events.push('rhs');return 77}),undefined);
  assert.deepEqual(events,['source','rhs','set:1']);assert.deepEqual(backing,[10,77,30]);events.length=0;
  assert.equal(m.read(target,()=>{events.push('source');return 1}),77);assert.deepEqual(events,['source','get:1']);events.length=0;
  panic(()=>m.write(target,()=>{events.push('source');return 'constructor'},()=>{events.push('rhs');return 0}));assert.deepEqual(events,['source']);events.length=0;
  const sourceError=Error('source');assert.throws(()=>m.write(target,()=>{events.push('source');throw sourceError},()=>{events.push('rhs');return 0}),e=>e===sourceError);assert.deepEqual(events,['source']);events.length=0;
  const rhsError=Error('rhs');assert.throws(()=>m.write(target,()=>{events.push('source');return 0},()=>{events.push('rhs');throw rhsError}),e=>e===rhsError);assert.deepEqual(events,['source','rhs']);assert.deepEqual(backing,[10,77,30]);
  assert.deepEqual(m.constantTarget(()=>2n,()=>99),[10,20,99]);
 "#,
        );
    }
}
#[test]
fn tokens_require_owned_prior_unique_bindings_and_cannot_escape_branches() {
    let mut m = ModuleBuilder::new();
    let index = m.numeric_index("index").unwrap();
    assert!(matches!(
        m.finish(vec![Stmt::expression(Expr::index_value(&index))], vec![]),
        Err(BuildError::OutOfScope(_))
    ));
    let mut m = ModuleBuilder::new();
    let index = m.numeric_index("index").unwrap();
    assert!(matches!(
        m.finish(
            vec![
                Stmt::checked_index(&index, number(0), 3),
                Stmt::checked_index(&index.clone(), number(1), 3)
            ],
            vec![]
        ),
        Err(BuildError::DuplicateBinding(_))
    ));
    let mut m = ModuleBuilder::new();
    let index = m.numeric_index("index").unwrap();
    assert!(matches!(
        m.finish(
            vec![
                Stmt::if_else(
                    Expr::boolean(true),
                    vec![Stmt::checked_index(&index, number(0), 3)],
                    vec![]
                ),
                Stmt::expression(Expr::index_value(&index))
            ],
            vec![]
        ),
        Err(BuildError::OutOfScope(_))
    ));
    let mut m = ModuleBuilder::new();
    let index = m.numeric_index("index").unwrap();
    assert!(matches!(
        m.finish(
            vec![Stmt::if_else(
                Expr::boolean(true),
                vec![Stmt::checked_index(&index, number(0), 3)],
                vec![Stmt::checked_index(&index, number(1), 3)]
            )],
            vec![]
        ),
        Err(BuildError::DuplicateBinding(_))
    ));
    let mut m = ModuleBuilder::new();
    let index = m.numeric_index("index").unwrap();
    assert!(matches!(
        m.finish(
            vec![Stmt::checked_index(&index, Expr::index_value(&index), 3)],
            vec![]
        ),
        Err(BuildError::OutOfScope(_))
    ));
    for kind in 0..3 {
        let mut foreign = ModuleBuilder::new();
        let index = foreign.numeric_index("index").unwrap();
        let mut m = ModuleBuilder::new();
        let array = m.symbol("array").unwrap();
        let bad = match kind {
            0 => Stmt::checked_index(&index, number(0), 3),
            1 => Stmt::expression(Expr::indexed_read(&array, &index)),
            _ => Stmt::indexed_write(&array, &index, number(0)),
        };
        assert!(matches!(
            m.finish(
                vec![Stmt::constant(&array, Expr::record(vec![])), bad],
                vec![]
            ),
            Err(BuildError::ForeignSymbol)
        ));
    }
    let mut foreign = ModuleBuilder::new();
    let array = foreign.symbol("array").unwrap();
    let mut m = ModuleBuilder::new();
    let index = m.numeric_index("index").unwrap();
    assert!(matches!(
        m.finish(
            vec![
                Stmt::checked_index(&index, number(0), 3),
                Stmt::expression(Expr::indexed_read(&array, &index))
            ],
            vec![]
        ),
        Err(BuildError::ForeignSymbol)
    ));
}
#[test]
fn unused_index_api_keeps_existing_output_and_token_captures_stay_lexical() {
    let mut m = ModuleBuilder::new();
    let array = m.symbol("array").unwrap();
    let index = m.numeric_index("index").unwrap();
    let read = m.symbol("read").unwrap();
    let result = m
        .finish(
            vec![
                Stmt::constant(&array, Expr::record(vec![number(7)])),
                Stmt::checked_index(&index, number(0), 1),
                Stmt::function(
                    &read,
                    vec![],
                    vec![Stmt::return_(Expr::indexed_read(&array, &index))],
                ),
            ],
            vec![("read".into(), read)],
        )
        .unwrap();
    run(result.source(), "assert.equal(m.read(),7);");
    let mut m = ModuleBuilder::new();
    let index = m.numeric_index("index").unwrap();
    let read = m.symbol("read").unwrap();
    assert!(matches!(
        m.finish(
            vec![
                Stmt::function(
                    &read,
                    vec![],
                    vec![Stmt::return_(Expr::index_value(&index))]
                ),
                Stmt::checked_index(&index, number(0), 1)
            ],
            vec![]
        ),
        Err(BuildError::OutOfScope(_))
    ));
    let mut m = ModuleBuilder::new();
    let answer = m.symbol("answer").unwrap();
    let result = m
        .finish(
            vec![Stmt::constant(&answer, number(42))],
            vec![("answer".into(), answer)],
        )
        .unwrap();
    assert_eq!(
        result.source(),
        "const $s0_answer = 42;\nexport { $s0_answer as answer };\n"
    );
    assert!(result.scopes().unresolved.is_empty());
}

#[test]
fn short_names_are_unique_across_the_letter_boundary_and_still_validate_hints() {
    let mut m = ModuleBuilder::with_short_names();
    assert!(m.symbol("invalid name").is_err());
    let mut names = std::collections::BTreeSet::new();
    let mut decls = vec![];
    for _ in 0..130 {
        let s = m.symbol("same").unwrap();
        assert!(names.insert(s.generated_name().to_owned()));
        decls.push(Stmt::constant(&s, number(1)));
    }
    let module = m.finish(decls, vec![]).unwrap();
    assert!(module.scopes().unresolved.is_empty());
}
