//! Live observations for read-only decision trees in the fixed-width
//! functional interchange. The source checker proves the owned interpretation.
//! This opt-in ABI additionally defines when JS observes a caller's properties.
use super::*;

const REFUSE: &str = "expected a read-only functional record decision tree";

pub fn compile_live_aeneas(input: &[u8], manifest: &[u8]) -> Result<LiveUnit> {
    let original = crate::compilation::compile("aeneas", input, manifest)?;
    let records = original.records();
    if original.boundary() != c::Boundary::CheckedRustScalars
        || !original.host_capabilities().is_empty()
        || original.external_abi().is_some()
        || !original.enums().is_empty()
        || records.iter().any(|layout| {
            layout.fields.is_empty()
                || layout
                    .fields
                    .iter()
                    .any(|field| !matches!(field.ty, Type::Bool | WORD))
        })
    {
        return Err(REFUSE.into());
    }
    let mut functions: Vec<_> = original
        .functions()
        .iter()
        .map(|f| f.ir().clone())
        .collect();
    let mut plan = Plan {
        products: true,
        offset: functions.len(),
        ..Plan::default()
    };
    for export in original.exports() {
        backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
        let public = export.function;
        let kernel = plan.register(public)?;
        if plan.roots.insert(public.0, kernel).is_none() {
            let mut body = functions[public.0].clone();
            specialize(&mut body, &mut plan)?;
            functions.push(body);
        }
    }
    // No private calls, implicit extra roots, or hidden record producers.
    if plan.roots.is_empty() || plan.roots.len() != plan.offset {
        return Err(REFUSE.into());
    }
    let sums = BTreeMap::new();
    let capabilities = plan
        .effects
        .iter()
        .enumerate()
        .map(|(i, op)| op.contract(i, records, &sums).map_err(|e| e.to_string()))
        .collect::<Result<Vec<_>>>()?;
    let core = c::CompilationUnit::validate_with_hosts(
        functions,
        original.exports().to_vec(),
        original.boundary(),
        original.profile(),
        records.to_vec(),
        vec![],
        capabilities,
    )
    .map_err(|e| e.to_string())?;
    let unit = Unit { core, sums };
    unit.check_boundary(true)?;
    Ok(LiveUnit { unit, plan })
}

// Each arm receives exactly its parent's receiver. Preserve the original
// blocks, result IDs, edges and field indices. No computed receiver, join,
// mutation, host import, or returned identity is permitted.
fn specialize(body: &mut c::Function, plan: &mut Plan) -> Result<()> {
    let [Type::Record(parent)] = *body.parameters.as_slice() else {
        return Err(REFUSE.into());
    };
    if !matches!(body.result, Type::Bool | WORD) {
        return Err(REFUSE.into());
    }
    body.parameters[0] = Type::WireRecord(parent);
    let mut reads = 0;
    for (i, block) in body.blocks.iter_mut().enumerate() {
        let [(receiver, ty)] = block.parameters.as_mut_slice() else {
            return Err(REFUSE.into());
        };
        if *ty != Type::Record(parent) {
            return Err(REFUSE.into());
        }
        *ty = Type::WireRecord(parent);
        let [step] = block.instructions.as_mut_slice() else {
            return Err(REFUSE.into());
        };
        match step.operation {
            Op::RecordField { record, field } if record == *receiver => {
                reads += 1;
                step.operation = plan.operation(
                    Observation::Field {
                        parent,
                        variant: None,
                        index: field,
                    },
                    vec![record],
                );
            }
            Op::Literal(
                c::Value::Bool(_)
                | c::Value::UInt {
                    ty: c::UInt::U32, ..
                },
            ) => {}
            _ => return Err(REFUSE.into()),
        }
        match &block.terminator {
            c::Terminator::Return(value) if *value == step.result => {}
            c::Terminator::Branch { condition, yes, no }
                if matches!(step.operation, Op::HostCall { .. })
                    && *condition == step.result
                    && [yes, no]
                        .iter()
                        .all(|e| e.target.0 > i && e.arguments == [*receiver]) => {}
            _ => return Err(REFUSE.into()),
        }
    }
    if reads == 0 {
        return Err(REFUSE.into());
    }
    Ok(())
}
