//! Fixed-width record-input interchange. The ordinary, private and hosted
//! documents keep their existing scalar decoder. In particular, none of
//! their result, loop-state or expression annotations acquire signed types.
use super::*;

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Leaf {
    Bool,
    U32,
    I32,
}
impl Leaf {
    fn scalar(self) -> Scalar {
        Scalar::Named(match self {
            Self::Bool => Primitive::Bool,
            Self::U32 => Primitive::U32,
            Self::I32 => Primitive::I32,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Products {
    version: u32,
    functions: Vec<Declaration<Leaf>>,
    records: Vec<Record<Leaf>>,
}

pub(crate) fn lower(bytes: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let input: Products = serde_json::from_slice(bytes)
        .map_err(|_| "expected a read-only functional record decision tree")?;
    if input.version != 1 || input.functions.len() != roots.len() {
        return Err("expected all functional product roots in version 1".into());
    }
    let mut functions = Vec::new();
    for decl in input.functions {
        if !matches!(decl.parameters.as_slice(), [Scalar::Record { .. }]) {
            return Err("expected a read-only functional record decision tree".into());
        }
        functions.push(Declaration {
            name: decl.name,
            parameters: decl.parameters,
            result: decl.result.scalar(),
            body: decl.body,
        });
    }
    let doc = Document {
        version: input.version,
        functions,
        records: input
            .records
            .into_iter()
            .map(|r| Record {
                name: r.name,
                fields: r
                    .fields
                    .into_iter()
                    .map(|f| Field {
                        name: f.name,
                        ty: f.ty.scalar(),
                    })
                    .collect(),
            })
            .collect(),
        enums: vec![],
        hosts: vec![],
        source_target: None,
    };
    lower_document(
        &doc,
        roots,
        &mut host_calls::Linked::default(),
        Features::Scalar,
        None,
    )
    .map(|(program, _)| program)
}
