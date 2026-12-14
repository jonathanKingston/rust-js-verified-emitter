//! Scoped edits for compact compiler-generated ES modules only.
use oxc::{
    allocator::Allocator,
    ast::{AstKind, ast::*},
    parser::Parser,
    semantic::SemanticBuilder,
    span::{GetSpan, SourceType},
};

fn closed(e: &Expression<'_>) -> bool {
    match e {
        Expression::NumericLiteral(_) | Expression::StringLiteral(_) => true,
        Expression::ParenthesizedExpression(p) => closed(&p.expression),
        Expression::ObjectExpression(o) => o.properties.iter().all(|p| {
            matches!(p,
 ObjectPropertyKind::ObjectProperty(prop) if !prop.shorthand &&
 matches!(&prop.key,PropertyKey::StaticIdentifier(k) if k.name!="__proto__") && closed(&prop.value))
        }),
        _ => false,
    }
}

/// Inline only private, nullary record factories in generated compact JS.
/// Resolve uses before any edits. A closed record can't call user code,
/// read a capture or observe a frame. Allocate it anew at the original call.
/// Keep unsupported inputs byte-for-byte, including dynamically scoped code.
pub fn inline_private_records(
    source: &str,
    private: &std::collections::BTreeSet<String>,
) -> Option<String> {
    let arena = Allocator::default();
    let parsed = Parser::new(&arena, source, SourceType::mjs()).parse();
    if parsed.fatal_error || !parsed.diagnostics.is_empty() {
        return None;
    }
    let result = SemanticBuilder::new()
        .with_build_nodes(true)
        .with_check_syntax_error(true)
        .build(&parsed.program);
    let sem = result.semantic;
    if !result.diagnostics.is_empty()
        || sem
            .scoping()
            .root_unresolved_references()
            .keys()
            .any(|n| n.to_string() == "eval")
    {
        return None;
    }
    let mut edits = Vec::new();
    for stmt in &parsed.program.body {
        let Statement::FunctionDeclaration(f) = stmt else {
            continue;
        };
        let (Some(id), Some(body)) = (&f.id, &f.body) else {
            continue;
        };
        if !private.contains(id.name.as_str())
            || f.r#async
            || f.generator
            || !f.params.items.is_empty()
            || f.params.rest.is_some()
            || !body.directives.is_empty()
            || f.span.size() > 160
        {
            continue;
        }
        let ret = match body.statements.as_slice() {
            [Statement::ReturnStatement(r)] => r,
            [
                Statement::VariableDeclaration(v),
                Statement::ReturnStatement(r),
            ] if v.kind == VariableDeclarationKind::Let
                && matches!(v.declarations.as_slice(),[d] if d.init.is_none() && matches!(d.id,BindingPattern::BindingIdentifier(_))) =>
            {
                r
            }
            _ => continue,
        };
        let Some(e @ Expression::ObjectExpression(_)) = &ret.argument else {
            continue;
        };
        if !closed(e) {
            continue;
        }
        let mut refs = sem.symbol_references(id.symbol_id.get()?);
        let Some(site) = refs.next() else { continue };
        if refs.next().is_some() {
            continue;
        }
        let AstKind::CallExpression(call) = sem.nodes().parent_kind(site.node_id()) else {
            continue;
        };
        if call.optional
            || !call.arguments.is_empty()
            || call.callee.span() != sem.nodes().get_node(site.node_id()).span()
        {
            continue;
        }
        edits.push((f.span, String::new()));
        edits.push((call.span, format!("({})", e.span().source_text(source))));
    }
    if edits.is_empty() {
        return None;
    }
    edits.sort_by_key(|(span, _)| span.start);
    let mut out = source.to_owned();
    for (span, value) in edits.into_iter().rev() {
        out.replace_range(span.start as usize..span.end as usize, &value);
    }
    super::analyse_module(&out).ok()?;
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn inline(s: &str) -> Option<String> {
        inline_private_records(s, &["make".to_owned()].into())
    }

    #[test]
    fn single_binding_at_call_site() {
        let src = "function make(){let v0;return {x:({y:0})};} function f(make){return make()} export function g(){return make()}";
        let out = inline(src).unwrap();
        assert_eq!(
            out,
            " function f(make){return make()} export function g(){return ({x:({y:0})})}"
        );
        assert!(inline_private_records(src, &Default::default()).is_none());
    }

    #[test]
    fn preserve_observable_bindings_and_effects() {
        for usage in [
            "make();make()",
            "make(effect())",
            "new make()",
            "make?.()",
            "make.call(null)",
            "use(make)",
            "export {make};make()",
            "make();eval('make')",
            "make.name",
            "make=other;make()",
        ] {
            assert!(
                inline(&format!("function make(){{return {{x:0}}}} {usage}")).is_none(),
                "{usage}"
            );
        }
        for function in [
            "export function make(){return {x:0}}",
            "async function make(){return {x:0}}",
            "function* make(){return {x:0}}",
            "function make(a=effect()){return {x:0}}",
            "function make(){side();return {x:0}}",
            "function make(){return {x:make()}}",
            "function make(){return {x:arguments}}",
            "function make(){return {x:this}}",
            "function make(){return {x:obj.value}}",
            "function make(){return {get x(){return 1}}}",
            "function make(){return {[key]:0}}",
            "function make(){return {__proto__:null}}",
            "function make(){return {...obj}}",
            "function make(){let x=side();return {x:0}}",
        ] {
            assert!(
                inline(&format!("{function} make()")).is_none(),
                "{function}"
            );
        }
    }
}
