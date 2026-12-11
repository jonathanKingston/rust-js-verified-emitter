//! Join the matched static locations with observations from the existing Core
//! interpreter. The host wrapper records operations without evaluating them.
use super::*;

#[derive(Default)]
pub(super) struct Recording {
    pub(super) host: Host,
    pub(super) events: Vec<Value>,
}

impl Recording {
    fn record<T>(
        &mut self,
        request: Value,
        result: Result<T, c::HostFailure>,
        encode: impl FnOnce(&T) -> Value,
    ) -> Result<T, c::HostFailure> {
        let outcome = match &result {
            Ok(value) => json!({"ok": encode(value)}),
            Err(error) => json!({"error": error.message}),
        };
        self.events
            .push(json!({"request": request, "outcome": outcome}));
        result
    }
}

impl c::Host for Recording {
    fn call(
        &mut self,
        capability: &c::HostCapability,
        args: &[c::Value],
    ) -> Result<c::Value, c::HostFailure> {
        let request = match args {
            [c::Value::Str(key)] => {
                json!({"kind": "read", "capability": capability.name, "key": key.as_ref()})
            }
            [c::Value::WireRecord { record, token }] => json!({
                "kind": "field", "capability": capability.name, "record": record.0, "receiver": token.to_string(),
            }),
            _ => panic!("unexpected restore host operands {args:?}"),
        };
        let result = self.host.call(capability, args);
        self.record(request, result, |value| match value {
            c::Value::OptionalWireRecord { record, token } => {
                json!({"record": record.0, "token": token.map(|token| token.to_string())})
            }
            c::Value::WireVector { element, token } => {
                json!({"element": element.0, "token": token.to_string()})
            }
            c::Value::UInt {
                ty: c::UInt::U32,
                value,
            } => json!(value),
            c::Value::String(value) => json!(value.as_ref()),
            c::Value::Bool(value) => json!(value),
            _ => panic!("unexpected restore observation result {value:?}"),
        })
    }

    fn wire_vector_length(
        &mut self,
        element: c::RecordId,
        token: u64,
    ) -> Result<u64, c::HostFailure> {
        let result = self.host.wire_vector_length(element, token);
        self.record(
            json!({"kind": "length", "element": element.0, "receiver": token.to_string()}),
            result,
            |value| json!(value.to_string()),
        )
    }

    fn wire_vector_element(
        &mut self,
        element: c::RecordId,
        token: u64,
        index: u64,
    ) -> Result<u64, c::HostFailure> {
        let result = self.host.wire_vector_element(element, token, index);
        self.record(
            json!({"kind": "element", "element": element.0, "receiver": token.to_string(), "index": index.to_string()}),
            result,
            |value| json!({"record": element.0, "token": value.to_string()}),
        )
    }
}

#[derive(Clone, Copy)]
pub(super) enum Stop {
    Return,
    HostFailure,
    Bounds,
}

pub(super) struct CheckedTrace {
    steps: Vec<(Value, &'static str)>,
    prefix: c::FunctionId,
    restore: c::FunctionId,
    snapshot: c::RecordId,
    row: c::RecordId,
    reader_capability: String,
    key: String,
}

impl CheckedTrace {
    pub(super) fn new(
        unit: &c::CompilationUnit,
        paths: &Value,
        prefix: c::FunctionId,
        snapshot: c::RecordId,
        row: c::RecordId,
    ) -> Self {
        let root = unit.functions()[prefix.0].ir();
        let [literal, read] = root.blocks[0].instructions.as_slice() else {
            panic!("checked mount storage entry");
        };
        let c::Operation::Literal(c::Value::Str(key)) = &literal.operation else {
            panic!("checked mount storage key");
        };
        let c::Operation::HostCall {
            capability,
            arguments,
        } = &read.operation
        else {
            panic!("checked mount reader");
        };
        assert_eq!(arguments, &[literal.result]);
        let reader = &unit.host_capabilities()[capability.0];
        assert_eq!(reader.result, c::Type::OptionalWireRecord(snapshot));
        let c::Terminator::MatchOptionalRecord { some, .. } = &root.blocks[0].terminator else {
            panic!("checked optional snapshot");
        };
        let c::Operation::Call {
            function: restore, ..
        } = root.blocks[some.target.0].instructions[0].operation
        else {
            panic!("checked restore call");
        };
        let mut steps = vec![(
            json!({"llbcSite": 1156, "coreBlock": 0, "coreValue": read.result.0}),
            "read",
        )];
        let paths = paths.as_array().unwrap();
        let continued = paths.iter().find(|path| path["continues"] == true).unwrap();
        let exited = paths
            .iter()
            .find(|path| path["choices"] == json!([false, false, false]))
            .unwrap();
        let continued = continued["sites"].as_array().unwrap();
        let exited = exited["sites"].as_array().unwrap();
        // One full iteration then the normal exit. The initial version and ID
        // checks run once, and the loop guard runs again after the back edge.
        for site in continued.iter().chain(&exited[2..]) {
            for phase in match site["wireEffect"]["kind"].as_str() {
                Some("field") => &["field"][..],
                Some("length") => &["guard_length"][..],
                Some("index") => &["lookup_length", "element"][..],
                _ => &[][..],
            } {
                steps.push((site.clone(), *phase));
            }
        }
        Self {
            steps,
            prefix,
            restore,
            snapshot,
            row,
            reader_capability: reader.name.clone(),
            key: key.to_string(),
        }
    }

    pub(super) fn observe(&self, events: &[Value], stop: Stop) -> Result<Value, &'static str> {
        if events.is_empty() || events.len() > self.steps.len() {
            return Err("unexpected restored observation count");
        }
        let mut captures = BTreeMap::<u64, &str>::new();
        let mut trace = Vec::new();
        for ((site, phase), event) in self.steps.iter().zip(events) {
            let source = site["llbcSite"].as_u64().unwrap();
            let location = json!({
                "function": if *phase == "read" { self.prefix.0 } else { self.restore.0 },
                "block": site["coreBlock"], "value": site["coreValue"],
            });
            let effect = &site["wireEffect"];
            let mut capture_type = None;
            let request = if *phase == "read" {
                capture_type = Some(("record", self.snapshot.0));
                json!({"kind": "read", "capability": self.reader_capability, "key": self.key})
            } else {
                let parent = effect["receiverSite"].as_u64().unwrap();
                let token = captures
                    .get(&parent)
                    .ok_or("missing source capture for wire operation")?;
                match *phase {
                    "field" => {
                        let record = if effect["recordRole"] == "snapshot" {
                            self.snapshot
                        } else {
                            self.row
                        };
                        let field = effect["field"].as_u64().unwrap();
                        if record == self.snapshot && field == 2 {
                            capture_type = Some(("element", self.row.0));
                        }
                        json!({"kind": "field", "capability": format!("@wire/{}/{field}", record.0),
                            "record": record.0, "receiver": token})
                    }
                    "element" => {
                        capture_type = Some(("record", self.row.0));
                        json!({"kind": "element", "element": self.row.0, "receiver": token, "index": "0"})
                    }
                    _ => json!({"kind": "length", "element": self.row.0, "receiver": token}),
                }
            };
            if request != event["request"] {
                return Err(
                    "compiled observation differs from the original typed capture or location",
                );
            }
            let outcome = &event["outcome"];
            if let Some(value) = outcome.get("ok") {
                if let Some((kind, layout)) = capture_type {
                    if value[kind] != layout {
                        return Err("compiled observation captured a different nominal layout");
                    }
                    let token = value["token"]
                        .as_str()
                        .ok_or("compiled observation lost its wire identity")?;
                    captures.insert(source, token);
                }
            } else if !matches!(stop, Stop::HostFailure)
                || events.len() != trace.len() + 1
                || !outcome["error"].is_string()
            {
                return Err("host failure did not stop the observed path immediately");
            }
            trace.push(
                json!({"llbcSite": source, "phase": phase, "core": location, "event": event}),
            );
        }
        let last = trace.last().unwrap();
        let outcome = &last["event"]["outcome"];
        let stop = match stop {
            Stop::Return if events.len() == self.steps.len() && outcome.get("error").is_none() => {
                json!({"kind": "return"})
            }
            Stop::HostFailure if outcome["error"].is_string() => {
                json!({"kind": "host_failure", "llbcSite": last["llbcSite"], "phase": last["phase"],
                    "core": last["core"], "cause": outcome["error"]})
            }
            Stop::Bounds if last["phase"] == "lookup_length" && outcome["ok"] == "0" => {
                json!({"kind": "bounds", "llbcSite": last["llbcSite"], "phase": last["phase"], "core": last["core"]})
            }
            _ => return Err("execution stopped before the source-matched terminal observation"),
        };
        Ok(json!({"observations": trace, "stop": stop}))
    }
}
