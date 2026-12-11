pub fn copy_via_owned_view(input: &str) -> String {
    let owned = String::from(input);
    String::from(owned.as_str())
}

pub fn test_owned_view(input: &str, before: u32, after: u32) -> u32 {
    let prefix = before + 1;
    let owned = String::from(input);
    let observed = if owned.as_str().is_empty() {
        after
    } else {
        after - 1
    };
    prefix + observed
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_unicode_nul_and_empty() {
        assert_eq!(copy_via_owned_view("é\0🦀"), "é\0🦀");
        assert_eq!(copy_via_owned_view(""), "");
        assert_eq!(test_owned_view("", 2, 5), 8);
        assert_eq!(test_owned_view("é", 2, 5), 7);
    }

    #[test]
    #[should_panic(expected = "attempt to add with overflow")]
    fn prefix_overflow() {
        test_owned_view("", u32::MAX, 9);
    }

    #[test]
    #[should_panic(expected = "attempt to subtract with overflow")]
    fn observed_nonempty_overflow() {
        test_owned_view("é", 0, 0);
    }
}
