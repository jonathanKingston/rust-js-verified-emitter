//! Counts unindented, single-hash ATX heading markers of the form `# `.

pub struct ScanState {
    pub phase: u32,
    pub headings: u32,
}

#[expect(
    clippy::collapsible_match,
    reason = "Charon introduces a guard borrow that the emitter does not support"
)]
pub fn scan(chunk: &[u8], mut phase: u32, mut headings: u32) -> ScanState {
    let mut offset = 0u32;
    while (offset as usize) < chunk.len() {
        let byte = chunk[offset as usize];
        offset += 1;
        match byte {
            b'\n' => {
                phase = 0;
                continue;
            }
            b'#' => {
                if phase == 0 {
                    phase = 1;
                    continue;
                }
            }
            b' ' => {
                if phase == 1 {
                    headings += 1;
                }
            }
            _ => {}
        }
        phase = 2;
    }
    ScanState { phase, headings }
}
