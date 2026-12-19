"""Extend pinned #328 in the build directory only. Keep its interpreter loops."""
import sys
from pathlib import Path

source, out = map(Path, sys.argv[1:])
js = (source / "runtime.mjs").read_text()
js = js[:js.index("export function createRuntime")]
js = js.replace("10, 10];", "10, 10, 7, 7, 7, 7, 7];")
js = js.replace("function execute", """const frames = new Float64Array(256 * 256);
export function execute""")
js = js.replace("i = stack.pop();", """i = stack.pop();
      const offset = stack.length * 256;
      r.set(frames.subarray(offset + 16, offset + 256), 16);""")
js = js.replace("if (op === 3) stack.push(i + 2 - (tag >>> 7));", """if (op === 3) {
        if (stack.length === 256) return false;
        frames.set(r, stack.length * 256);
        stack.push(i + 2 - (tag >>> 7));
      }""")
js = js.replace("jump = true;\n    } else if (op === 21) {", """jump = true;\n    } else if (op === 31) {
      const p = word(b, i-2);
      r[d] = word(b, p) + 65536 * word(b, p+2);
    } else if (op === 30) {
      if (!y) return false;
      r[d] = Math.floor(x / y);
    } else if (op >= 27 && op <= 29) {
      if (x >= data.length) return false;
      if (op === 27) r[d] = data[x];
      if (op === 28) { data[x] = y; r[d] = 0; }
      if (op === 29) {
        const size = word(b, y);
        data.set(b.subarray(y+2,y+2+size), x);
        r[d] = x + size;
      }
    } else if (op === 21) {""", 1)
(out / "runtime.mjs").write_text(js)
(out / "isa.rs").write_bytes((source / "isa.rs").read_bytes())
rust = (source / "wasm.rs").read_text()
rust = rust.replace("/// # Safety", """#[unsafe(no_mangle)]
pub static mut WORDS: [u32; 2097152] = [0; 2097152];
static mut FRAMES: [[f64; 256]; 256] = [[0.; 256]; 256];

/// # Safety""")
rust = rust.replace("let mut depth = 0;", """let mut depth = 0;
    let words = unsafe { &mut *core::ptr::addr_of_mut!(WORDS) };
    let frames = unsafe { &mut *core::ptr::addr_of_mut!(FRAMES) };""")
rust = rust.replace("depth -= 1;", """depth -= 1;
                r[16..].copy_from_slice(&frames[depth][16..]);""")
rust = rust.replace("calls[depth] = ip", """if depth == 256 { return false; }
                    frames[depth].copy_from_slice(r);
                    calls[depth] = ip""")
rust = rust.replace("MOV => x,", """MOV => x,
                    27 => words[x as usize] as f64,
                    28 => { words[x as usize] = y as u32; 0. }
                    29 => {
                        let len = u16::from_le_bytes([b[y as usize], b[y as usize+1]]) as usize;
                        for j in 0..len {
                            words[x as usize+j] = b[y as usize+2+j] as u32;
                        }
                        x + len as f64
                    }
                    30 => {
                        if y == 0. { return false; }
                        ((x as u32)/(y as u32)) as f64
                    }
                    31 => {
                        let p = u16::from_le_bytes([b[ip-2], b[ip-1]]) as usize;
                        u32::from_le_bytes([b[p], b[p+1], b[p+2], b[p+3]]) as f64
                    }""")
(out / "wasm.rs").write_text(rust)
