include!("llbc_nested_loans_fixture.rs");

use std::{
    io::{self, BufRead},
    panic::{AssertUnwindSafe, catch_unwind, set_hook},
};

fn main() {
    set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut input = line.split_whitespace().map(|value| value.parse().unwrap());
        let count = input.next().unwrap();
        let delta = input.next().unwrap();
        assert!(input.next().is_none());
        let mut app = App {
            model: Model {
                count,
                started: false,
            },
            sibling: false,
        };
        let result = catch_unwind(AssertUnwindSafe(|| via_parent(&mut app, delta)));
        let public = catch_unwind(|| (run(count, delta), run_owned(count, delta)));
        if let Ok(result) = result {
            assert_eq!(public.unwrap(), (result, result));
            println!(
                "{{\"outcome\":\"ok\",\"answer\":{result},\"count\":{},\"started\":{},\"sibling\":{}}}",
                app.model.count, app.model.started, app.sibling
            );
        } else {
            assert!(public.is_err());
            println!(
                "{{\"outcome\":\"panic\",\"count\":{},\"started\":{},\"sibling\":{}}}",
                app.model.count, app.model.started, app.sibling
            );
        }
    }
}
