// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compatibility adapter for the existing import-free, single-threaded Wasm
//! comparison module. Native and Charon builds do not include this module.
use super::Run;

// SAFETY: This is only built for the non-shared comparison module. Each Wasm
// instance has its own linear memory, exports execute synchronously, and the
// module has no imports that could reenter it. No reference escapes an export.
static mut SLOT: Run = Run::start();

// Only the linked comparison renderer needs to borrow the live run. Its
// caller is private, synchronous, and only runs pure rendering and local
// memory operations. No game export is invoked while this borrow is live.
#[cfg(feature = "linked-render")]
pub(super) fn with_run<T>(draw: impl FnOnce(&Run) -> T) -> T {
    // SAFETY: same single-instance/no-import restrictions as the ABI above.
    unsafe { draw(&*core::ptr::addr_of!(SLOT)) }
}

#[unsafe(no_mangle)]
pub extern "C" fn tile(x: i32, y: i32) -> u32 {
    super::tile(x, y)
}

#[unsafe(no_mangle)]
pub extern "C" fn reset() {
    unsafe { SLOT = Run::start(); }
}

#[unsafe(no_mangle)]
pub extern "C" fn step(dx: f32, dy: f32, dt: f32) {
    unsafe { (*core::ptr::addr_of_mut!(SLOT)).walk(dx, dy, dt); }
}

#[unsafe(no_mangle)]
pub extern "C" fn interact(id: u32, aligned: u32) -> i32 {
    unsafe { (*core::ptr::addr_of_mut!(SLOT)).interact(id, aligned == 1) }
}

#[unsafe(no_mangle)]
pub extern "C" fn raised(x: i32, y: i32) -> u32 {
    super::raised(x, y)
}

#[unsafe(no_mangle)]
pub extern "C" fn wrench(dx: f32, dy: f32) -> u32 {
    unsafe { (*core::ptr::addr_of_mut!(SLOT)).wrench(dx, dy) }
}

#[unsafe(no_mangle)]
pub extern "C" fn vicinity() -> u32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).nearby() }
}

#[unsafe(no_mangle)]
pub extern "C" fn cabinet_x(i: usize) -> f32 {
    super::cabinet_x(i)
}

#[unsafe(no_mangle)]
pub extern "C" fn cabinet_y(i: usize) -> f32 {
    super::cabinet_y(i)
}

#[unsafe(no_mangle)]
pub extern "C" fn cabinet_half(i: usize) -> f32 {
    super::cabinet_half(i)
}

#[unsafe(no_mangle)]
pub extern "C" fn camera_x() -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).camera_x() }
}

#[unsafe(no_mangle)]
pub extern "C" fn camera_y() -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).camera_y() }
}

#[unsafe(no_mangle)]
pub extern "C" fn relays() -> u32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).relays() }
}

#[unsafe(no_mangle)]
pub extern "C" fn elapsed() -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).elapsed() }
}

#[unsafe(no_mangle)]
pub extern "C" fn flood() -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).flood() }
}

#[unsafe(no_mangle)]
pub extern "C" fn depth(x: i32, y: i32) -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).depth(x, y) }
}

#[unsafe(no_mangle)]
pub extern "C" fn air() -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).air() }
}

#[unsafe(no_mangle)]
pub extern "C" fn failed() -> u32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).failed() }
}

#[unsafe(no_mangle)]
pub extern "C" fn creature_active() -> u32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).creature_active() }
}

#[unsafe(no_mangle)]
pub extern "C" fn creature_x() -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).creature_x() }
}

#[unsafe(no_mangle)]
pub extern "C" fn creature_y() -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).creature_y() }
}

#[unsafe(no_mangle)]
pub extern "C" fn creature_state() -> u32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).creature_state() }
}

#[unsafe(no_mangle)]
pub extern "C" fn algae_active() -> u32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).algae_active() }
}

#[unsafe(no_mangle)]
pub extern "C" fn algae_x() -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).algae_x() }
}

#[unsafe(no_mangle)]
pub extern "C" fn algae_y() -> f32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).algae_y() }
}

#[unsafe(no_mangle)]
pub extern "C" fn creature_hits() -> u32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).creature_hits() }
}

#[unsafe(no_mangle)]
pub extern "C" fn creature_hit_kind() -> u32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).creature_hit_kind() }
}

#[unsafe(no_mangle)]
pub extern "C" fn repaired() -> u32 {
    unsafe { (*core::ptr::addr_of!(SLOT)).repaired() }
}
