#[path = "llbc_external_unmount_fixture.rs"]
mod fixture;

use fixture::{Bucket, Entry, drain};
use std::{
    panic,
    sync::{Arc, Mutex},
};

static OBSERVED: Mutex<Vec<u32>> = Mutex::new(Vec::new());
static FAILURE: Mutex<Option<Arc<u32>>> = Mutex::new(None);

#[unsafe(no_mangle)]
pub extern "Rust" fn dispose_value(value: u32) {
    OBSERVED.lock().unwrap().push(value);
    let failure = FAILURE.lock().unwrap().clone();
    if let Some(error) = failure {
        panic::panic_any(error);
    }
}

fn entry(value: u32) -> Entry {
    Entry {
        selected: true,
        value,
    }
}

fn bucket(values: &[u32]) -> Bucket {
    Bucket {
        label: 81,
        entries: values.iter().copied().map(entry).collect(),
        alternate: vec![entry(11)],
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let mut normal = bucket(&[0, 7, u32::MAX]);
    drain(&mut normal);
    drain(&mut normal);
    assert!(normal.entries.is_empty());
    assert_eq!(normal.label, 81);
    assert_eq!(normal.alternate[0].value, 11);

    let error = Arc::new(43);
    *FAILURE.lock().unwrap() = Some(error.clone());
    let mut failing = bucket(&[12, 13]);
    let result = panic::catch_unwind(panic::AssertUnwindSafe(|| drain(&mut failing)))
        .unwrap_err()
        .downcast::<Arc<u32>>()
        .unwrap();
    assert!(Arc::ptr_eq(&error, &result));
    assert_eq!(failing.entries.len(), 1);
    assert_eq!(failing.entries[0].value, 13);
    assert_eq!(failing.alternate[0].value, 11);
    println!("{:?}", OBSERVED.lock().unwrap().as_slice());
}
