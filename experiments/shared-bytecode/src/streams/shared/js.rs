//! Build-time ES module output from the same validated bodies, independent
//! of the register instructions. Use only integer IDs for local names.
use super::*;
use std::fmt::Write;

pub(super) fn storage(width: usize) -> String {
    let fields = (0..width).map(|n| format!("v{n}:0")).collect::<Vec<_>>();
    format!("{{{}}}", fields.join(","))
}

impl Module {
    pub(super) fn entry(&self, layout: &Layout) -> usize {
        self.functions
            .iter()
            .find(|f| matches!(f.body.first(),Some(Step::Label(l)) if *l==layout.label))
            .unwrap()
            .sig
            .id
    }
    pub(super) fn emit_js(&self, p: &Program, out: &str) -> Result<()> {
        let mut code = String::from(
            r#"
function panic(){throw Error("Rust panic")}
function read(b,i){if(i>=b.length)panic();return b[i]}
function add(x,y){const n=x+y;if(n>4294967295)panic();return n}
function slice(b){if(!(b instanceof Uint8Array)||b.length>4294967295)throw TypeError("Expected a Rust byte slice")}
function word(x){if(!Number.isInteger(x)||x<0||x>4294967295)throw RangeError("Expected a Rust u32");return x}
function flag(x){if(typeof x!=="boolean")throw TypeError("Expected a Rust bool");return +x}
"#,
        );
        code.push_str("function sub(x,y){if(x<y)panic();return x-y}\nfunction rem(x,y){if(!y)panic();return x%y||0}\n");
        code.push_str("function mul(x,y){const n=x*y;if(n>4294967295)panic();return n}\n");
        writeln!(code, "const table={};", serde_json::to_string(&p.data)?)?;
        // Only exports with no internal callers can bypass the array ABI.
        let mut roots = BTreeMap::new();
        for (_, layout) in &p.exports {
            roots.insert(self.entry(layout), layout);
        }
        for f in &self.functions {
            for op in &f.body {
                if let Step::Call { callee, .. } = op {
                    roots.remove(callee);
                }
            }
        }
        for f in &self.functions {
            let s = &f.sig;
            write!(code, "function f{}(b", s.id)?;
            for a in &s.args {
                write!(code, ",x{a}")?;
            }
            if s.outputs.len() > 1 && !roots.contains_key(&s.id) {
                write!(code, ",out")?;
            }
            writeln!(code, "){{")?;
            structured::emit(&mut code, self, f, roots.get(&s.id).copied())?;
            writeln!(code, "}}")?;
        }
        for (name, f) in &p.exports {
            let id = self.entry(f);
            if roots.contains_key(&id) {
                writeln!(
                    code,
                    "export {{f{id} as {}}};",
                    serde_json::to_string(name)?
                )?;
                continue;
            }
            write!(code, "function api{id}(b")?;
            for (_, s) in &f.args[1..] {
                write!(code, ",x{s}")?;
            }
            write!(code, "){{slice(b);const r=f{id}(b")?;
            for (t, s) in &f.args[1..] {
                write!(code, ",{}(x{s})", if *t == Flag { "flag" } else { "word" })?;
            }
            if f.fields.len() > 1 {
                write!(code, ",{}", storage(f.fields.len()))?;
            }
            write!(code, ");return ")?;
            let result = |ty: Ty, i: usize| {
                let cast = if ty == Flag { "!!" } else { "" };
                if f.fields.len() <= 1 {
                    format!("{cast}r")
                } else {
                    format!("{cast}r.v{i}")
                }
            };
            if f.fields.is_empty() {
                code.push_str(&result(f.result, 0));
            } else {
                code.push('{');
                for (i, (k, t)) in f.fields.iter().enumerate() {
                    write!(code, "{}:{},", serde_json::to_string(k)?, result(*t, i))?;
                }
                code.push('}');
            }
            writeln!(
                code,
                "}} export {{api{id} as {}}};",
                serde_json::to_string(name)?
            )?;
        }
        std::fs::write(format!("{out}.mjs"), code)?;
        Ok(())
    }
}

pub(super) fn arithmetic(op: c::Arithmetic) -> &'static str {
    match op {
        c::Arithmetic::Add => "add",
        c::Arithmetic::Sub => "sub",
        c::Arithmetic::Rem => "rem",
        c::Arithmetic::Mul => "mul",
        _ => unreachable!("validated scalar"),
    }
}
