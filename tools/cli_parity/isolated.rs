// Compile the adapter as a separate crate, without the production binary's
// modules. Keep the same decision and diagnostic on the opt-in branch.
#[path = "../../emitter/src/shared_cli.rs"]
mod shared_cli;

fn main() {
    let mut args = std::env::args_os().skip(1);
    assert_eq!(
        args.next().as_deref(),
        Some(std::ffi::OsStr::new("--shared"))
    );
    if let Err(error) = shared_cli::run(&args.collect::<Vec<_>>()) {
        eprintln!("LLBC emission failed: {error}");
        std::process::exit(1);
    }
}
