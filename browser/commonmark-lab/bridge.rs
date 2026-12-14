#![no_std]

mod renderer;
use renderer::*;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

// Single synchronous call at a time. The host writes at most 16 KiB.
// Return a pointer to the repr(C) record, copied before the next call.
#[unsafe(no_mangle)]
pub static mut INPUT: [u8; 16384] = [0; 16384];
static mut OUTPUT: core::mem::MaybeUninit<Op> = core::mem::MaybeUninit::uninit();

#[unsafe(no_mangle)]
pub extern "C" fn step(len: usize, index: u32, span: bool) -> *const Op {
    if len > 16384 {
        core::arch::wasm32::unreachable();
    }
    unsafe {
        let bytes = core::slice::from_raw_parts(core::ptr::addr_of!(INPUT).cast(), len);
        let result = if span {
            inline(bytes, index)
        } else {
            block(bytes, len as u32)
        };
        let out = core::ptr::addr_of_mut!(OUTPUT).cast::<Op>();
        out.write(result);
        out
    }
}
