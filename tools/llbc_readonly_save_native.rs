#[path = "llbc_fresh_host_record_fixture.rs"]
mod fixture;
use std::{cell::RefCell, panic, sync::Arc};
type State = (Option<u32>, Option<Arc<u32>>, Vec<String>);
thread_local! { static HOST: RefCell<State> = RefCell::default(); }

#[unsafe(no_mangle)]
fn open_saved(key: &str) -> Option<fixture::SavedCount> {
    assert_eq!(key, "read-count");
    HOST.with_borrow_mut(|(input, _, trace)| {
        trace.push("open".to_owned());
        input.map(|value| fixture::SavedCount { value })
    })
}

#[unsafe(no_mangle)]
fn persist(key: &str, record: &fixture::Snapshot) {
    assert_eq!(key, "fixture");
    assert_eq!(record.version, 1);
    assert!(record.tasks.is_empty());
    HOST.with_borrow_mut(|(_, fail, trace)| {
        trace.push(format!("write:{}", record.next_id));
        if let Some(error) = fail {
            panic::panic_any(error.clone());
        }
    });
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let [count, save, fault]: [String; 3] = std::env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    let failure = Arc::new(102);
    let mode: u32 = save.parse().unwrap();
    HOST.with_borrow_mut(|host| {
        *host = (
            (count != "none").then(|| count.parse().unwrap()),
            (fault == "fail").then(|| failure.clone()),
            vec![],
        )
    });
    let result = panic::catch_unwind(|| fixture::save_readonly_if(mode));
    match result {
        Ok(count) => println!("{count}"),
        Err(error) => {
            assert!(Arc::ptr_eq(
                &failure,
                &error.downcast::<Arc<u32>>().unwrap()
            ));
            println!("failure");
        }
    }
    HOST.with_borrow(|(_, _, trace)| println!("{}", trace.join(",")));
}
