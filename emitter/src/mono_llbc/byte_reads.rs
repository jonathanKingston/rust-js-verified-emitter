//! Fuse a checked byte-slice conversion only when the Result and array
//! are moved directly into their consumers and their storage ends there.
use super::*;

struct Unary<'a> {
    src: usize,
    dst: usize,
    sig: &'a V,
}

impl<'a> Module<'a> {
    fn unary_move(&self, stmt: &V, expected: &str) -> Option<Unary<'a>> {
        let x = &stmt["kind"]["Call"];
        let call = &x["call"];
        let [arg] = list(&call["args"]).ok()? else {
            return None;
        };
        let i = id(&call["func"]["Regular"]["kind"]["Fun"]).ok()?;
        let d = &self.t["fun_decls"][i];
        if path(d).ok()? != expected || self.emits_body(d, expected) {
            return None;
        }
        Some(Unary {
            src: id(&arg["Move"]["kind"]["Local"]).ok()?,
            dst: id(&x["dest"]["kind"]["Local"]).ok()?,
            sig: &d["signature"],
        })
    }

    pub(super) fn be_read(&self, stmts: &[V]) -> Option<(usize, usize)> {
        let [convert, end_src, unwrap, end_result, decode, end_array, ..] = stmts else {
            return None;
        };
        let a = self.unary_move(convert, "core::convert::try_into")?;
        let b = self.unary_move(unwrap, "core::result::unwrap")?;
        let c = self.unary_move(decode, "core::num::from_be_bytes")?;
        if a.dst != b.src
            || b.dst != c.src
            || end_src["kind"]["StorageDead"] != a.src
            || end_result["kind"]["StorageDead"] != b.src
            || end_array["kind"]["StorageDead"] != c.src
            || a.sig["output"] != b.sig["inputs"][0]
            || b.sig["output"] != c.sig["inputs"][0]
            || ops::array_len(&b.sig["output"]).ok()? != 4
            || scalar(&c.sig["output"]) != "U32"
        {
            return None;
        }
        Some((a.src, c.dst))
    }
}
