#[path = "llbc_fresh_host_record_fixture.rs"]
mod fixture;

use std::{
    panic,
    sync::{Arc, Mutex},
};

type Write = (String, u32, u32, usize);
static WRITES: Mutex<Vec<Write>> = Mutex::new(Vec::new());
static FAILURE: Mutex<Option<Arc<u32>>> = Mutex::new(None);

#[unsafe(no_mangle)]
pub extern "Rust" fn persist(key: &str, snapshot: &fixture::Snapshot) {
    WRITES.lock().unwrap().push((
        key.into(),
        snapshot.version,
        snapshot.next_id,
        snapshot.tasks.len(),
    ));
    let failure = FAILURE.lock().unwrap().clone();
    if let Some(error) = failure {
        panic::panic_any(error);
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for next_id in [0, 9, u32::MAX] {
        fixture::save_fresh(next_id);
    }
    let error = Arc::new(263);
    *FAILURE.lock().unwrap() = Some(error.clone());
    let failure = panic::catch_unwind(|| fixture::save_fresh(14))
        .unwrap_err()
        .downcast::<Arc<u32>>()
        .unwrap();
    assert!(Arc::ptr_eq(&error, &failure));
    assert_eq!(
        *WRITES.lock().unwrap(),
        [
            ("fixture".into(), 1, 0, 0),
            ("fixture".into(), 1, 9, 0),
            ("fixture".into(), 1, u32::MAX, 0),
            ("fixture".into(), 1, 14, 0),
        ]
    );
    println!(
        "native: one ordered write per call, exact owned fields, original panic identity passed"
    );
}
