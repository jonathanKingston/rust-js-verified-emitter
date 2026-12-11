#[path = "llbc_readonly_optional_caller_fixture.rs"]
mod fixture;
use std::{cell::RefCell, panic, sync::Arc};

struct Host {
    input: Option<u32>,
    result: u32,
    fail_at: String,
    failure: Arc<()>,
    trace: Vec<String>,
}

thread_local! {
    static HOST: RefCell<Option<Host>> = const { RefCell::new(None) };
}

#[unsafe(no_mangle)]
fn open_input(key: &str) -> Option<fixture::Input> {
    HOST.with_borrow_mut(|host| {
        let host = host.as_mut().unwrap();
        host.trace.push(format!("open:{key}"));
        host.input.map(|first| fixture::Input { first })
    })
}

#[unsafe(no_mangle)]
fn lookup(input: u32) -> u32 {
    HOST.with_borrow_mut(|host| {
        let host = host.as_mut().unwrap();
        host.trace.push(format!("lookup:{input}"));
        if host.fail_at == "lookup" {
            panic::panic_any(host.failure.clone());
        }
        host.result
    })
}

#[unsafe(no_mangle)]
fn successor(input: u32) -> u32 {
    HOST.with_borrow_mut(|host| {
        host.as_mut().unwrap().trace.push(format!("next:{input}"));
        if input == 17 { 23 } else { 0 }
    })
}

#[unsafe(no_mangle)]
fn detach(input: u32) {
    HOST.with_borrow_mut(|host| {
        let host = host.as_mut().unwrap();
        host.trace.push(format!("detach:{input}"));
        if host.fail_at == "detach" {
            panic::panic_any(host.failure.clone());
        }
    });
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let [input, result, fail_at]: [String; 3] = std::env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .unwrap();
    let failure = Arc::new(());
    HOST.with_borrow_mut(|host| {
        *host = Some(Host {
            input: (input != "none").then(|| input.parse().unwrap()),
            result: result.parse().unwrap(),
            fail_at,
            failure: failure.clone(),
            trace: vec![],
        });
    });
    match panic::catch_unwind(fixture::observe) {
        Ok(result) => println!("{result}"),
        Err(error) => {
            assert!(Arc::ptr_eq(&error.downcast::<Arc<()>>().unwrap(), &failure));
            println!("error");
        }
    }
    HOST.with_borrow(|host| println!("{}", host.as_ref().unwrap().trace.join(",")));
}
