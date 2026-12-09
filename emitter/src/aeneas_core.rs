//! Closed functional scalar interchange from elaborated Aeneas declarations.
//! Parameters use typed signature positions, never application-specific slots.
use core_ir as c;
use serde::Deserialize;
use serde_json::Value;
type Result<T> = std::result::Result<T, String>;
#[derive(Deserialize, Clone, Copy)]
#[serde(rename_all = "lowercase")]
enum Scalar {
    U32,
    Bool,
}
impl Scalar {
    fn core(self) -> c::Type {
        match self {
            Self::U32 => c::Type::UInt(c::UInt::U32),
            Self::Bool => c::Type::Bool,
        }
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Declaration {
    name: String,
    parameters: Vec<Scalar>,
    result: Scalar,
    body: Value,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    version: u32,
    functions: Vec<Declaration>,
}
fn parts(v: &Value) -> Result<(&str, &[Value])> {
    let a = v.as_array().ok_or("expected tagged array")?;
    let (tag, args) = a.split_first().ok_or("empty scalar node")?;
    Ok((tag.as_str().ok_or("expected scalar tag")?, args))
}
struct Lower {
    next: usize,
    blocks: Vec<Option<c::Block>>,
    signature: Vec<c::Type>,
    budget: usize,
}
impl Lower {
    fn fresh(&mut self) -> c::ValueId {
        let v = c::ValueId(self.next);
        self.next += 1;
        v
    }
    fn push(&mut self, out: &mut Vec<c::Instruction>, operation: c::Operation) -> c::ValueId {
        let result = self.fresh();
        out.push(c::Instruction { result, operation });
        result
    }
    fn atom(
        &mut self,
        v: &Value,
        params: &[c::ValueId],
        out: &mut Vec<c::Instruction>,
    ) -> Result<c::ValueId> {
        match parts(v)? {
            ("param", [index]) => {
                let index = usize::try_from(index.as_u64().ok_or("expected parameter index")?)
                    .map_err(|_| "parameter index overflow")?;
                params
                    .get(index)
                    .copied()
                    .ok_or_else(|| "unknown parameter".into())
            }
            ("literal", [n]) => {
                let value = u32::try_from(n.as_u64().ok_or("expected u32 literal")?)
                    .map_err(|_| "u32 literal out of range")?;
                Ok(self.push(
                    out,
                    c::Operation::Literal(c::Value::UInt {
                        ty: c::UInt::U32,
                        value: value.into(),
                    }),
                ))
            }
            ("boolean", [b]) => Ok(self.push(
                out,
                c::Operation::Literal(c::Value::Bool(b.as_bool().ok_or("expected Boolean")?)),
            )),
            _ => Err("unsupported scalar atom".into()),
        }
    }
    fn condition(
        &mut self,
        v: &Value,
        params: &[c::ValueId],
        out: &mut Vec<c::Instruction>,
    ) -> Result<c::ValueId> {
        match parts(v)? {
            (tag @ ("less" | "greater"), [a, b]) => {
                let left = self.atom(a, params, out)?;
                let right = self.atom(b, params, out)?;
                Ok(self.push(
                    out,
                    c::Operation::Compare {
                        ty: c::Type::UInt(c::UInt::U32),
                        op: if tag == "less" {
                            c::Comparison::Less
                        } else {
                            c::Comparison::Greater
                        },
                        left,
                        right,
                    },
                ))
            }
            _ => self.atom(v, params, out),
        }
    }
    fn block(&mut self, t: &Value) -> Result<usize> {
        self.budget = self
            .budget
            .checked_sub(1)
            .ok_or("functional block budget exceeded")?;
        let index = self.blocks.len();
        self.blocks.push(None);
        let parameters: Vec<_> = self
            .signature
            .clone()
            .into_iter()
            .map(|ty| (self.fresh(), ty))
            .collect();
        let params: Vec<_> = parameters.iter().map(|p| p.0).collect();
        let mut out = vec![];
        let terminator = match parts(t)? {
            ("ret", [a]) => c::Terminator::Return(self.atom(a, &params, &mut out)?),
            (tag @ ("add" | "sub"), [a, b]) => {
                let left = self.atom(a, &params, &mut out)?;
                let right = self.atom(b, &params, &mut out)?;
                let result = self.push(
                    &mut out,
                    c::Operation::Binary {
                        ty: c::UInt::U32,
                        op: if tag == "add" {
                            c::Arithmetic::Add
                        } else {
                            c::Arithmetic::Sub
                        },
                        overflow: c::Overflow::Checked,
                        left,
                        right,
                    },
                );
                c::Terminator::Return(result)
            }
            ("branch", [condition, y, n]) => {
                let condition = self.condition(condition, &params, &mut out)?;
                let yes = c::Edge {
                    target: c::BlockId(self.block(y)?),
                    arguments: params.clone(),
                };
                let no = c::Edge {
                    target: c::BlockId(self.block(n)?),
                    arguments: params,
                };
                c::Terminator::Branch { condition, yes, no }
            }
            _ => return Err("unsupported Aeneas result/effect node".into()),
        };
        self.blocks[index] = Some(c::Block {
            parameters,
            instructions: out,
            terminator,
        });
        Ok(index)
    }
}
pub fn lower(bytes: &[u8], roots: &[String]) -> Result<Vec<c::ValidatedFunction>> {
    let doc: Document =
        serde_json::from_slice(bytes).map_err(|e| format!("Aeneas scalar JSON: {e}"))?;
    if doc.version != 1 {
        return Err("unsupported Aeneas scalar version".into());
    }
    let mut names = std::collections::BTreeSet::new();
    if doc
        .functions
        .iter()
        .any(|d| d.name.is_empty() || !names.insert(&d.name))
    {
        return Err("duplicate/empty functional declaration".into());
    }
    roots
        .iter()
        .map(|root| {
            let d = doc
                .functions
                .iter()
                .find(|d| &d.name == root)
                .ok_or("missing functional root")?;
            let signature = d.parameters.iter().map(|t| t.core()).collect();
            let mut lower = Lower {
                next: 0,
                blocks: vec![],
                signature,
                budget: 127,
            };
            lower.block(&d.body)?;
            c::Function {
                parameters: lower.signature,
                result: d.result.core(),
                blocks: lower.blocks.into_iter().map(Option::unwrap).collect(),
            }
            .validate(c::PointerWidth::Bits64)
            .map_err(|e| format!("Core validation: {e}"))
        })
        .collect()
}
