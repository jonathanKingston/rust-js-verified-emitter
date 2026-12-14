#[path = "engine.rs"]
mod engine;

#[cfg(target_arch = "wasm32")]
#[unsafe(no_mangle)]
pub static mut WORDS: [u32; 2097152] = [0; 2097152];

#[cfg(not(target_arch = "wasm32"))]
thread_local! {
    static WORDS:std::cell::RefCell<Vec<u32>>=std::cell::RefCell::new(vec![0;2097152]);
}

#[unsafe(no_mangle)]
pub fn load_word(i: u32) -> u32 {
    #[cfg(target_arch = "wasm32")]
    unsafe {
        WORDS[i as usize]
    }
    #[cfg(not(target_arch = "wasm32"))]
    WORDS.with_borrow(|w| w[i as usize])
}
#[unsafe(no_mangle)]
pub fn store_word(i: u32, n: u32) {
    #[cfg(target_arch = "wasm32")]
    unsafe {
        WORDS[i as usize] = n;
    }
    #[cfg(not(target_arch = "wasm32"))]
    WORDS.with_borrow_mut(|w| w[i as usize] = n);
}
#[unsafe(no_mangle)]
pub fn literal(mut i: u32, text: &str) -> u32 {
    for b in text.bytes() {
        store_word(i, b as u32);
        i += 1;
    }
    i
}

#[cfg(target_arch = "wasm32")]
#[unsafe(no_mangle)]
pub extern "C" fn render(n: u32) -> u32 {
    engine::render(n)
}

#[cfg(not(target_arch = "wasm32"))]
fn main() -> std::io::Result<()> {
    use std::io::{Read, Write};
    let mut input = std::io::stdin().lock();
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let dictionary = std::fs::read(std::env::args().nth(1).unwrap())?;
    for (i, c) in dictionary.into_iter().enumerate() {
        store_word(2000000 + i as u32, c as u32);
    }
    let mut word = [0; 4];
    while input.read(&mut word[..1])? != 0 {
        input.read_exact(&mut word[1..])?;
        let n = u32::from_le_bytes(word);
        assert!(n <= 32768);
        let mut bytes = vec![0; n as usize];
        input.read_exact(&mut bytes)?;
        for (i, c) in bytes.into_iter().enumerate() {
            store_word(32 + i as u32, c as u32);
        }
        let len = engine::render(n);
        out.write_all(&len.to_le_bytes())?;
        for i in 0..len {
            out.write_all(&[u8::try_from(load_word(1200000 + i)).unwrap()])?;
        }
    }
    out.flush()
}
