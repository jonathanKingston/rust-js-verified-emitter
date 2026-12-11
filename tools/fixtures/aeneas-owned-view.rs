#[inline(never)]
pub fn observe(view: &str, after: u32) -> u32 {
    if view.is_empty() { after } else { after - 1 }
}

pub fn probe(owner: &String, before: u32, after: u32) -> u32 {
    let prefix = before + 1;
    let view = owner.as_str();
    let observed = observe(view, after);
    prefix + observed
}

pub fn escaping(owner: &String) -> &str {
    owner.as_str()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_unicode_nul_and_empty_text() {
        let text = String::from("é\0🦀");
        let view = escaping(&text);
        assert_eq!(view.as_ptr(), text.as_ptr());
        assert_eq!(view.as_bytes(), &[195, 169, 0, 240, 159, 166, 128]);
        assert_eq!(probe(&text, 0, 1), 1);
        assert_eq!(probe(&String::new(), 0, 1), 2);
    }

    #[test]
    #[should_panic(expected = "attempt to add with overflow")]
    fn earlier_overflow_precedes_the_nonempty_consumer() {
        probe(&String::from("é"), u32::MAX, 0);
    }

    #[test]
    #[should_panic(expected = "attempt to subtract with overflow")]
    fn nonempty_consumer_fails_before_final_addition() {
        probe(&String::from("é"), 0, 0);
    }
}
