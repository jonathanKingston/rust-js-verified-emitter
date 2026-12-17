//! Closed constructors only. Aeneas determines the chosen variant, field
//! order and values. Its positional slots are private to this interchange.
use super::*;
use serde_json::json;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    aeneas_payload_outputs: Document<Declaration, Record<Value>>,
}

const INVALID: &str = "expected a closed scalar payload constructor";

fn operand(v: &Value) -> bool {
    matches!(parts(v), Ok(("param" | "literal" | "boolean", [_])))
}

fn constructor(tree: &Value, count: usize, depth: usize) -> Result<()> {
    if depth == 0 {
        return Err("payload constructor depth exceeded".into());
    }
    match parts(tree)? {
        ("branch", [test, yes, no]) => {
            match parts(test)? {
                ("param", [_]) => {}
                ("equal", [a, b])
                    if matches!(parts(a)?, ("param", [_]))
                        && matches!(parts(b)?, ("literal", [_])) => {}
                _ => return Err(INVALID.into()),
            }
            constructor(yes, count, depth - 1)?;
            constructor(no, count, depth - 1)
        }
        ("ret", [value]) => {
            let ("record", [root, slots]) = parts(value)? else {
                return Err(INVALID.into());
            };
            let slots = slots.as_array().ok_or(INVALID)?;
            if root != 0 || slots.len() != count {
                return Err(INVALID.into());
            }
            let mut active = false;
            for (i, slot) in slots.iter().enumerate() {
                match parts(slot)? {
                    ("none", [ty]) if ty == &json!({"record":i+1}) => {}
                    ("some", [payload]) if !active => {
                        let ("record", [id, args]) = parts(payload)? else {
                            return Err(INVALID.into());
                        };
                        if id != (i + 1)
                            || !args.as_array().is_some_and(|xs| xs.iter().all(operand))
                        {
                            return Err(INVALID.into());
                        }
                        active = true;
                    }
                    _ => return Err(INVALID.into()),
                }
            }
            if !active {
                return Err(INVALID.into());
            }
            Ok(())
        }
        _ => Err(INVALID.into()),
    }
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(crate::llbc::Source, String, crate::compilation::Program)> {
    let Envelope {
        aeneas_payload_outputs: doc,
    } = serde_json::from_slice(input).map_err(|e| format!("Aeneas payload output: {e}"))?;
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let [f] = doc.functions.as_slice() else {
        return Err(INVALID.into());
    };
    if roots != std::slice::from_ref(&f.name)
        || !f
            .parameters
            .iter()
            .all(|p| matches!(p, Scalar::Named(Primitive::U32 | Primitive::Bool)))
        || !matches!(f.result, Scalar::Record { record: 0 })
    {
        return Err(INVALID.into());
    }
    let count = doc.records.len().checked_sub(1).ok_or(INVALID)?;
    constructor(&f.body, count, 33)?;
    let (nominal, program) = lower_rows(doc, roots)?;
    Ok((source, nominal, program))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Reads {
    aeneas_payload_reads: Document<Declaration, Record<Value>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Maps {
    aeneas_payload_maps: Document<Declaration, Record<Value>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Pairs {
    aeneas_payload_pairs: Document<Declaration, Record<Value>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ObservationMode {
    Read,
    Map,
    Pair,
}

pub(crate) fn read(
    input: &[u8],
    mode: ObservationMode,
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<(
    crate::llbc::Source,
    String,
    Vec<String>,
    crate::compilation::Program,
)> {
    let mapping = mode == ObservationMode::Map;
    let pairs = mode == ObservationMode::Pair;
    let doc = if pairs {
        serde_json::from_slice::<Pairs>(input)
            .map_err(|e| format!("Aeneas payload pairs: {e}"))?
            .aeneas_payload_pairs
    } else if mapping {
        serde_json::from_slice::<Maps>(input)
            .map_err(|e| format!("Aeneas payload maps: {e}"))?
            .aeneas_payload_maps
    } else {
        serde_json::from_slice::<Reads>(input)
            .map_err(|e| format!("Aeneas payload reads: {e}"))?
            .aeneas_payload_reads
    };
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    let names: Vec<_> = doc.functions.iter().map(|f| f.name.clone()).collect();
    if pairs {
        let [f] = doc.functions.as_slice() else {
            return Err("expected one binary payload reader".into());
        };
        if roots != names
            || !matches!(
                f.parameters.as_slice(),
                [Scalar::Record { record: 0 }, Scalar::Record { record: 0 }]
            )
            || !matches!(f.result, Scalar::Named(Primitive::U32))
        {
            return Err("expected one binary payload reader".into());
        }
        let (nominal, program) = lower_rows(doc, roots)?;
        return Ok((source, nominal, names, program));
    }
    if mapping && names.len() != 1 {
        return Err("expected one unary payload map".into());
    }
    if !(1..=2).contains(&names.len())
        || roots.len() != 1
        || roots.first() != names.first()
        || doc.functions.iter().any(|f| {
            !matches!(f.parameters.as_slice(), [Scalar::Record { record: 0 }])
                || if mapping {
                    !matches!(f.result, Scalar::Record { record: 0 })
                } else {
                    !matches!(f.result, Scalar::Named(Primitive::U32))
                }
        })
    {
        return Err("expected one unary payload reader and at most one helper".into());
    }
    // Only the exact public forwarding call may link a private observer.
    if names.len() == 2 && doc.functions[0].body != json!(["call", names[1], [["param", 0]]]) {
        return Err("invalid payload forwarding call".into());
    }
    let (nominal, program) = lower_rows(doc, roots)?;
    Ok((source, nominal, names, program))
}

fn lower_rows(
    doc: Document<Declaration, Record<Value>>,
    roots: &[String],
) -> Result<(String, crate::compilation::Program)> {
    let [outer, rows @ ..] = doc.records.as_slice() else {
        return Err(INVALID.into());
    };
    if doc.version != 1
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || !(2..=32).contains(&rows.len())
        || outer.fields.len() != rows.len()
        || rows.iter().all(|r| r.fields.is_empty())
    {
        return Err(INVALID.into());
    }
    let mut records = vec![Record {
        name: outer.name.clone(),
        fields: vec![],
    }];
    for (i, (slot, row)) in outer.fields.iter().zip(rows).enumerate() {
        if slot.ty != json!({"option":{"record":i+1}})
            || row.name != format!("{}.{}", outer.name, slot.name)
            || row.fields.len() > 16
        {
            return Err("invalid functional payload layout".into());
        }
        records[0].fields.push(Field {
            name: slot.name.clone(),
            ty: Scalar::Option {
                option: OptionPayload::Record(i + 1),
            },
        });
        let mut fields = Vec::new();
        for (j, field) in row.fields.iter().enumerate() {
            let ty = match field.ty.as_str() {
                Some("u32") => Primitive::U32,
                Some("bool") => Primitive::Bool,
                _ => return Err(INVALID.into()),
            };
            if field.name != format!("_{j}") {
                return Err("expected positional payload field".into());
            }
            fields.push(Field {
                name: field.name.clone(),
                ty: Scalar::Named(ty),
            });
        }
        records.push(Record {
            name: row.name.clone(),
            fields,
        });
    }
    let nominal = outer.name.clone();
    let program = lower_scalar_document(
        Document {
            version: 1,
            functions: doc.functions,
            records,
            enums: vec![],
            hosts: vec![],
            source_target: None,
        },
        roots,
        Features::WordOutputs,
    )?;
    Ok((nominal, program))
}
