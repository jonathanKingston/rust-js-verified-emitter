#![no_std]
mod csv;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

#[unsafe(no_mangle)]
pub static mut INPUT: [u8; 4096] = [0; 4096];

#[unsafe(no_mangle)]
pub extern "C" fn next(len: usize, at: u32, state: u32) -> u32 {
    // The instance has no imports or concurrent writers. JS fills INPUT
    // before each chunk, and the slice cannot outlive this call.
    let input = unsafe { &*core::ptr::addr_of!(INPUT) };
    let event = csv::scan(&input[..len], at, state);
    (event.end << 5) | (event.state << 3) | event.kind
}
