//! Combine uninterrupted JE runs with a common scrutinee. A label is an
//! entry point, so it must always end the run. Keys are immediate bytes.
//! A repeated key keeps its first destination as in the original code.
use super::*;

pub(super) struct Cases {
    pub count: usize,
    by_key: BTreeMap<u8, usize>,
}

pub(super) fn find(p: &Program) -> BTreeMap<usize, Cases> {
    let keys: BTreeMap<_, _> = p
        .pool
        .iter()
        .filter_map(|(&n, &id)| Some((id, u8::try_from(n).ok()?)))
        .collect();
    let mut groups = BTreeMap::new();
    let mut i = 0;
    while i < p.code.len() {
        let first = &p.code[i];
        let mut cases = Cases {
            count: 0,
            by_key: BTreeMap::new(),
        };
        for ins in &p.code[i..] {
            if ins.op != JE || ins.x != first.x {
                break;
            }
            let Some(&key) = keys.get(&ins.y) else { break };
            cases.by_key.entry(key).or_insert(ins.label);
            cases.count += 1;
        }
        let start = i;
        i += cases.count.max(1);
        if cases.by_key.len() >= 3 {
            groups.insert(start, cases);
        }
    }
    groups
}

impl Cases {
    pub fn table_bytes(&self) -> usize {
        let low = *self.by_key.first_key_value().unwrap().0;
        let high = *self.by_key.last_key_value().unwrap().0;
        4 + 2 * (usize::from(high - low) + 1)
    }

    pub fn emit(&self, slot: u8, out: &mut Vec<u8>, patches: &mut Vec<(usize, usize)>) {
        out.extend([MATCH, slot]);
        let low = *self.by_key.first_key_value().unwrap().0;
        let high = *self.by_key.last_key_value().unwrap().0;
        out.extend([low, high - low]);
        for key in low..=high {
            if let Some(&label) = self.by_key.get(&key) {
                patches.push((out.len(), label));
            }
            out.extend([0, 0]);
        }
    }
}
