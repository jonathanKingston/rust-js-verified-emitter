//! Private shared view specialization. The only reachable addresses are
//! flat, internally constructed primitive products. Their fields never
//! change, no reference escapes and no callee can inspect identity.
use super::*;

fn referent(ty: &Value) -> Option<&Value> {
    ty["Untagged"].get("Ref").map(|r| &r[1])
}

fn flat(ty: &Value, records: &BTreeSet<usize>) -> bool {
    let adt = &ty["Untagged"]["Adt"];
    keys(adt, &["id", "generics", "builtin"])
        && adt["builtin"].is_null()
        && adt["generics"] == empty_generics()
        && index(&adt["id"]).is_ok_and(|id| records.contains(&id))
}

pub(super) fn lower(t: &mut Value, roots: &BTreeSet<usize>) -> Result<()> {
    let mut records = BTreeSet::new();
    for d in array(&t["type_decls"])?
        .iter()
        .filter(|d| local(d) && !generic(d))
    {
        if d["ptr_metadata"] != "None"
            || !array(&d["kind"]["Struct"])?
                .iter()
                .all(|f| f["ty"]["Untagged"].get("Scalar").is_some())
        {
            return Err("generic records must be flat primitive products".into());
        }
        records.insert(index(&d["def_id"])?);
    }
    let decls = array(&t["fun_decls"])?;
    for (id, d) in decls.iter().enumerate().filter(|(_, d)| local(d)) {
        // Resolve trait calls first, but decode the original borrow forms
        // before any value adaptation can erase malformed enum payloads.
        let _: llbc::Body = serde_json::from_value(d["body"].clone())
            .map_err(|e| format!("specialized body: {e}"))?;
        let inputs = array(&d["signature"]["inputs"])?;
        let body = &d["body"]["Structured"];
        let locals = array(&body["locals"]["locals"])?;
        if index(&body["locals"]["arg_count"])? != inputs.len()
            || locals.len() <= inputs.len()
            || locals[0]["ty"] != d["signature"]["output"]
            || referent(&locals[0]["ty"]).is_some()
        {
            return Err("generic units require owned results and exact formals".into());
        }
        let bound = index(&body["bound_body_regions"])?;
        for (i, l) in locals.iter().enumerate() {
            let ty = &l["ty"];
            if l["index"] != i {
                return Err("generic local index mismatch".into());
            }
            if let Some(inner) = referent(ty) {
                let r = &ty["Untagged"]["Ref"];
                if !flat(inner, &records)
                    || !keys(&r[0], &["Body"])
                    || index(&r[0]["Body"])? >= bound
                    || array(r)?.len() != 3
                    || r[2] != "Shared"
                {
                    return Err(
                        "generic specialization requires scoped shared flat products".into(),
                    );
                }
            } else if ty["Untagged"].get("Scalar").is_none() && !flat(ty, &records) {
                return Err("unsupported generic local type".into());
            }
        }
        for (input, local) in inputs.iter().zip(&locals[1..]) {
            let ok = match referent(input) {
                Some(inner) => {
                    !roots.contains(&id)
                        && input["Untagged"]["Ref"][2] == "Shared"
                        && referent(&local["ty"]) == Some(inner)
                }
                None => input["Untagged"].get("Scalar").is_some() && input == &local["ty"],
            };
            if !ok {
                return Err(
                    "generic units require scalar public inputs and exact private formals".into(),
                );
            }
        }
        let mut plan = Plan {
            decls,
            locals,
            defined: (1..=inputs.len()).collect(),
            consumed: BTreeSet::new(),
        };
        plan.check(&body["body"])?;
    }
    // This derived table no longer has trait calls. Only the sealed local
    // non-lang-item impls checked above are discharged. Foreign implementations
    // are still checked by ordinary record/destructor admission.
    for item in t["trait_impls"]
        .as_array_mut()
        .ok_or("missing trait impls")?
    {
        if local(item) {
            *item = Value::Null;
        }
    }
    let functions = t["fun_decls"].as_array_mut().ok_or("missing functions")?;
    for (id, d) in functions.iter_mut().enumerate().filter(|(_, d)| local(d)) {
        if !roots.contains(&id) {
            d["item_meta"]["name"] = json!([{"Ident":[format!("$specialized_{id}"),0]}]);
            d["item_meta"]["attr_info"]["public"] = json!(false);
            d["src"] = json!("Normal");
        }
        d["generics"]["regions"] = json!([]);
        rewrite(&mut d["signature"]);
        rewrite(&mut d["body"]["Structured"]);
    }
    Ok(())
}

struct Plan<'a> {
    decls: &'a [Value],
    locals: &'a [Value],
    defined: BTreeSet<usize>,
    consumed: BTreeSet<usize>,
}

impl Plan<'_> {
    fn destination(&mut self, p: &Value) -> Result<()> {
        let id = index(&p["kind"]["Local"]).map_err(|_| "generic units refuse projected writes")?;
        if p["ty"]["Untagged"].get("Scalar").is_none() && !self.defined.insert(id) {
            return Err("reassignment of an immutable generic product".into());
        }
        Ok(())
    }
    fn call(&mut self, c: &Value) -> Result<()> {
        let id = index(&c["call"]["func"]["Regular"]["kind"]["Fun"])?;
        let d = self
            .decls
            .get(id)
            .filter(|d| local(d))
            .ok_or("unresolved generic callee")?;
        let args = array(&c["call"]["args"])?;
        let inputs = array(&d["signature"]["inputs"])?;
        if c["call"]["safety"] != "Inherit"
            || c["dest"]["ty"] != d["signature"]["output"]
            || args.len() != inputs.len()
        {
            return Err("specialized call result, safety or arity mismatch".into());
        }
        self.destination(&c["dest"])?;
        for (arg, param) in args.iter().zip(inputs) {
            let moved = &arg["Move"];
            if referent(param) != referent(&moved["ty"]) {
                return Err("specialized call changed a shared argument".into());
            }
            if referent(param).is_some() {
                let id = index(&moved["kind"]["Local"])?;
                if !self.consumed.insert(id) {
                    return Err("duplicate shared view transfer".into());
                }
            }
        }
        Ok(())
    }
    fn check(&mut self, node: &Value) -> Result<()> {
        if let Some(id) = node["kind"].get("Local") {
            let local = self.locals.get(index(id)?).ok_or("unknown generic local")?;
            if !keys(&node["kind"], &["Local"]) || local["ty"] != node["ty"] {
                return Err("generic place annotation mismatch".into());
            }
        }
        if let Some(projection) = node["kind"].get("Projection") {
            let base = &projection[0];
            if projection[1] == "Deref" {
                if !base["kind"]["Local"].is_u64()
                    || referent(&base["ty"]) != Some(&node["ty"])
                    || self.consumed.contains(&index(&base["kind"]["Local"])?)
                {
                    return Err("generic dereference lost its shared local".into());
                }
            } else if referent(&base["ty"]).is_some() {
                return Err("shared field requires an explicit dereference".into());
            }
        }
        if let Some(assign) = node.get("Assign") {
            self.destination(&assign[0])?;
            let ty = &assign[0]["ty"];
            if let Some(borrow) = assign[1].get("Ref") {
                let tuple = json!({"Untagged":{"Adt":{"id":0,"builtin":"Tuple","generics":empty_generics()}}});
                let place = &borrow["place"];
                if !keys(borrow, &["kind", "place", "ptr_metadata"])
                    || borrow["kind"] != "Shared"
                    || referent(ty) != Some(&place["ty"])
                    || !(place["kind"]["Local"].is_u64()
                        || place["kind"]["Projection"][1] == "Deref")
                    || borrow["ptr_metadata"]
                        != json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":tuple}}})
                {
                    return Err("generic products require an exact shared borrow".into());
                }
            } else if referent(ty).is_some()
                || ty["Untagged"].get("Adt").is_some() && assign[1].get("Aggregate").is_none()
            {
                return Err("generic product assignment requires a fresh aggregate".into());
            }
        }
        if let Some(c) = node.get("Call") {
            self.call(c)?;
        }
        if node.get("Loop").is_some() || node.get("Drop").is_some() || node.get("Global").is_some()
        {
            return Err("unsupported effect in shared generic body".into());
        }
        match node {
            Value::Object(map) => {
                for v in map.values() {
                    self.check(v)?;
                }
            }
            Value::Array(items) => {
                for v in items {
                    self.check(v)?;
                }
            }
            _ => {}
        }
        Ok(())
    }
}

// Transfer the already checked immutable value into the Core value path.
// Move here is the LLBC value operand used by Core; the source relation is
// still a shared read. No operand is evaluated twice or moved across a call.
fn rewrite(node: &mut Value) {
    if let Some(assign) = node.get_mut("Assign")
        && let Some(borrow) = assign[1].get("Ref")
    {
        assign[1] = json!({"Use":[{"Move":borrow["place"]},"Yes"]});
    }
    if let Some(call) = node.get_mut("Call") {
        call["call"]["func"]["Regular"]["generics"]["regions"] = json!([]);
    }
    if node["kind"]["Projection"][1] == "Deref" {
        *node = node["kind"]["Projection"][0].take();
    }
    if let Some(reference) = referent(node) {
        *node = reference.clone();
    }
    match node {
        Value::Object(map) => map.values_mut().for_each(rewrite),
        Value::Array(items) => items.iter_mut().for_each(rewrite),
        _ => {}
    }
}
