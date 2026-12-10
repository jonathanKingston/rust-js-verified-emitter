//! Genuine Rust Wasm control with explicit handwritten scalar ABI adapters.
#[path = "llbc_u8_switch_bridge.rs"]
mod bridge;
#[path = "llbc_u8_switch_fixture.rs"]
mod fixture;
#[unsafe(no_mangle)]
pub extern "C" fn boundary(value: u32) -> u32 {
    fixture::boundary(u8::try_from(value).unwrap()) as u32
}
#[unsafe(no_mangle)]
pub extern "C" fn grouped(value: u32) -> u32 {
    fixture::grouped(u8::try_from(value).unwrap()) as u32
}
#[unsafe(no_mangle)]
pub extern "C" fn local(value: u32) -> u32 {
    fixture::local(u8::try_from(value).unwrap()) as u32
}
#[unsafe(no_mangle)]
pub extern "C" fn returning(value: u32) -> u32 {
    fixture::returning(u8::try_from(value).unwrap()) as u32
}
#[unsafe(no_mangle)]
pub extern "C" fn looping(value: u32, steps: u32) -> u32 {
    fixture::looping(u8::try_from(value).unwrap(), steps) as u32
}
#[unsafe(no_mangle)]
pub extern "C" fn byte_state(value: u32, steps: u32) -> u32 {
    fixture::byte_state(u8::try_from(value).unwrap(), steps) as u32
}
#[unsafe(no_mangle)]
pub extern "C" fn bridge(value: u32) -> u32 {
    bridge::bridge(value)
}
