//! One synchronous frame per instance, no imports. The loader grows linear
//! memory past the end of static storage and copies a fresh slice per call.
#![no_std]
#[allow(dead_code)]
mod isa;
use isa::*;
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    core::arch::wasm32::unreachable()
}

#[unsafe(no_mangle)]
pub static mut CODE: [u8; 65536] = [0; 65536];
#[unsafe(no_mangle)]
pub static mut REGISTERS: [f64; 256] = [0.; 256];

/// # Safety
/// Only the trusted loader may enter this function. It installs the compiler's
/// program and the input view at base..base+len in disjoint linear memory.
/// The instance has no imports, callbacks or concurrent execution.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn run(mut ip: usize, base: usize, len: usize) -> bool {
    // Only trusted compiler output. No callbacks and no heap or allocator.
    let (b, r) = unsafe {
        (
            &*core::ptr::addr_of!(CODE),
            &mut *core::ptr::addr_of_mut!(REGISTERS),
        )
    };
    let mut calls = [0usize; 256];
    let mut depth = 0;
    loop {
        let jump = b[ip] & 64 != 0;
        let op = b[ip] & 63;
        let short = (b[ip] >> 7) as usize;
        let width = 2 - short;
        ip += 1;
        match op {
            RET => {
                if depth == 0 {
                    return true;
                }
                depth -= 1;
                ip = calls[depth];
            }
            TRAP => return false,
            JMP | CALL => {
                if op == CALL {
                    calls[depth] = ip + width;
                    depth += 1
                }
                ip = if short != 0 {
                    ip + b[ip] as usize - BRANCH_BIAS as usize
                } else {
                    u16::from_le_bytes([b[ip], b[ip + 1]]) as usize
                };
            }
            MATCH => {
                let value = r[b[ip] as usize] as usize;
                let key = value.wrapping_sub(b[ip + 1] as usize);
                let width = b[ip + 2] as usize + 1;
                ip += 3;
                if key < width {
                    let at = ip + 2 * key;
                    let to = u16::from_le_bytes([b[at], b[at + 1]]) as usize;
                    if to != 0 {
                        ip = to;
                        continue;
                    }
                }
                ip += width * 2;
            }
            NEXT => {
                let dst = b[ip] as usize;
                let idx = b[ip + 1] as usize;
                let i = r[idx] as usize;
                ip += 2;
                if i >= len {
                    ip = if short != 0 {
                        ip + b[ip] as usize - BRANCH_BIAS as usize
                    } else {
                        u16::from_le_bytes([b[ip], b[ip + 1]]) as usize
                    };
                } else {
                    r[dst] =
                        unsafe { core::ptr::with_exposed_provenance::<u8>(base + i).read() as f64 };
                    r[idx] += 1.;
                    ip += width;
                }
            }
            25 | 26 => {
                let yes = (r[b[ip] as usize] == 0.) == (op == 25);
                ip += 1;
                ip = if yes {
                    if short != 0 {
                        ip + b[ip] as usize - BRANCH_BIAS as usize
                    } else {
                        u16::from_le_bytes([b[ip], b[ip + 1]]) as usize
                    }
                } else {
                    ip + width
                };
            }
            32..=47 => {
                r[b[ip] as usize] = (op - 32) as f64;
                ip += 1;
            }
            INC | 48..=63 => {
                let dst = if op == INC {
                    ip += 1;
                    b[ip - 1]
                } else {
                    op - 15
                };
                let v = &mut r[dst as usize];
                *v += 1.;
                if *v > 4294967295. {
                    return false;
                }
            }
            _ => {
                let branch = (JE..=JLE).contains(&op);
                let binary = op >= ADD && op != NOT && op != TABLE;
                let mut d = 0;
                let (x, y) = {
                    if !branch {
                        d = b[ip] as usize;
                        ip += 1
                    }
                    let x = r[b[ip] as usize];
                    ip += 1;
                    let y = if binary {
                        ip += 1;
                        r[b[ip - 1] as usize]
                    } else {
                        0.
                    };
                    (x, y)
                };
                let v = match op {
                    MOV => x,
                    TABLE => {
                        let i = x as usize;
                        if i >= u16::from_le_bytes([b[2], b[3]]) as usize {
                            return false;
                        }
                        b[4 + i] as f64
                    }
                    INDEX => {
                        let i = x as usize;
                        if i >= len {
                            return false;
                        }
                        // JS supplies [base,base+len) in additional Wasm pages.
                        unsafe { core::ptr::with_exposed_provenance::<u8>(base + i).read() as f64 }
                    }
                    SUBTRACT => {
                        if x < y {
                            return false;
                        }
                        x - y
                    }
                    REMAINDER => {
                        if y == 0. {
                            return false;
                        }
                        ((x as u32) % (y as u32)) as f64
                    }
                    ADD | MULTIPLY => {
                        let v = if op == ADD { x + y } else { x * y };
                        if v > 4294967295. {
                            return false;
                        }
                        v
                    }
                    _ => {
                        let test = match op {
                            NOT => x == 0.,
                            EQ | JE => x == y,
                            NE | JNE => x != y,
                            LT | JLT => x < y,
                            GT | JGT => x > y,
                            JGE => x >= y,
                            JLE => x <= y,
                            _ => core::arch::wasm32::unreachable(),
                        };
                        if branch {
                            ip = if test {
                                if short != 0 {
                                    ip + b[ip] as usize - BRANCH_BIAS as usize
                                } else {
                                    u16::from_le_bytes([b[ip], b[ip + 1]]) as usize
                                }
                            } else {
                                ip + width
                            };
                            continue;
                        }
                        test as u8 as f64
                    }
                };
                r[d] = v;
            }
        }
        if jump {
            ip = if short != 0 {
                ip + b[ip] as usize - BRANCH_BIAS as usize
            } else {
                u16::from_le_bytes([b[ip], b[ip + 1]]) as usize
            };
        }
    }
}
