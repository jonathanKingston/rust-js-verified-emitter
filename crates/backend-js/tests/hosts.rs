//! Whole-module host imports lowered through Oxc and run against a JS host.
use core_ir::*;
use std::{fs, path::PathBuf, process::Command};
#[path = "../../core-ir/tests/support/hosts.rs"]
mod fixtures;

struct Folder(PathBuf);
impl Folder {
    fn new(generated: &str, host: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "core-host-js-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("generated.mjs"), generated).unwrap();
        fs::write(dir.join("dom-checked.mjs"), host).unwrap();
        Self(dir)
    }
    fn run(&self, script: &str) -> String {
        let output = Command::new("node")
            .args(["--input-type=module", "--eval", script])
            .arg(self.0.join("generated.mjs"))
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    }
}
impl Drop for Folder {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

/// A scripted DOM host: `globalThis.dom` chooses results and records calls.
const HOST: &str = r#"
const dom = globalThis.dom;
export function dom_first_child(parent) { dom.log.push(["first", parent]); return dom.first; }
export function dom_append(parent, child) {
  dom.log.push(["append", parent, child]);
  if (dom.throwAppend) throw new DOMException("bad", "HierarchyRequestError");
  return dom.appendResult;
}
export function dom_is_connected(node) { dom.log.push(["connected", node]); return dom.connected; }
"#;

#[test]
fn host_imports_lower_to_named_imports_with_checked_results() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = fixtures::unit(profile).unwrap();
        let module = backend_js::lower_unit(&unit).unwrap();
        let source = module.source();
        assert!(
            source.starts_with(
                "import { dom_first_child as $s0_host } from \"./dom-checked.mjs\";\n\
                 import { dom_append as $s1_host } from \"./dom-checked.mjs\";\n\
                 import { dom_is_connected as $s2_host } from \"./dom-checked.mjs\";\n"
            ),
            "{source}"
        );
        assert!(module.scopes().unresolved.iter().all(|g| g != "dom_append"));
        let folder = Folder::new(source, HOST);
        let script = r#"
import { pathToFileURL } from "node:url";
import assert from "node:assert/strict";
const dom = globalThis.dom = { log: [], first: 7, connected: true, appendResult: undefined };
const m = await import(pathToFileURL(process.argv[1]));
const reset = (patch) => { Object.assign(dom, { log: [], first: 7, connected: true, appendResult: undefined, throwAppend: false }, patch); };
reset({});
assert.equal(m.move_first(1, 2), true);
assert.deepEqual(dom.log, [["first", 1], ["append", 2, 7], ["connected", 7]]);
// Unit results are discarded rather than observed.
reset({ appendResult: 42, connected: false });
assert.equal(m.move_first(1, 2), false);
// A zero child panics before any later host effect.
reset({ first: 0 });
assert.throws(() => m.move_first(1, 2), { message: "Rust panic" });
assert.deepEqual(dom.log, [["first", 1]]);
// Host exceptions propagate unchanged and stop later calls.
reset({ throwAppend: true });
assert.throws(() => m.move_first(1, 2), { name: "HierarchyRequestError" });
assert.equal(dom.log.length, 2);
// Ill-typed host results are rejected before use.
for (const first of [-1, 1.5, 2 ** 32, "7", 7n, null, undefined, true]) {
  reset({ first });
  assert.throws(() => m.move_first(1, 2), RangeError, String(first));
  assert.equal(dom.log.length, 1);
}
for (const connected of [0, 1, "true", null, undefined]) {
  reset({ connected });
  assert.throws(() => m.move_first(1, 2), TypeError, String(connected));
}
// Public arguments keep the checked u32 boundary, before any host call.
reset({});
assert.throws(() => m.move_first(-1, 2), RangeError);
assert.deepEqual(dom.log, []);
console.log("host imports pass");
"#;
        assert_eq!(folder.run(script), "host imports pass\n");
    }
}

#[test]
fn host_calls_need_the_closed_unit_import_table() {
    // A private kernel has no import table, so it refuses host calls.
    let unit = fixtures::unit(PointerWidth::Bits64).unwrap();
    assert!(matches!(
        backend_js::lower_scalar_private(&unit.functions()[0]),
        Err(backend_js::LoweringError::UnsupportedOperation(ValueId(2)))
    ));
    let substituted = [backend_js::HostImport {
        capability: fixtures::FIRST_CHILD,
        specifier: "./substitute.mjs",
        exported_name: "dom_first_child",
    }];
    assert_eq!(
        backend_js::lower_unit_with_host_imports(&unit, &substituted).unwrap_err(),
        backend_js::LoweringError::InvalidHostImport(fixtures::FIRST_CHILD),
    );
}
