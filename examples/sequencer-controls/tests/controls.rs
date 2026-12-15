use sequencer_controls::{seconds, timing};

#[test]
fn agrees_with_the_original_float_rounding_across_the_controls() {
    for bpm in 60..=180 {
        for swing in 0..=35 {
            let expected_base = (15_000_000.0 / f64::from(bpm)).round();
            let expected_delta = (expected_base * f64::from(swing) / 100.0).round();
            for offbeat in [false, true] {
                let t = timing(bpm, swing, offbeat);
                assert_eq!(f64::from(t.base), expected_base);
                assert_eq!(f64::from(t.delta), expected_delta);
                assert_eq!(t.phase, u32::from(offbeat));
                let interval = if offbeat {
                    t.base - t.delta
                } else {
                    t.base + t.delta
                };
                assert_eq!(seconds(f64::from(interval)), f64::from(interval) / 1e6);
            }
        }
    }
}

#[test]
#[should_panic(expected = "divide by zero")]
fn zero_tempo_panics() {
    timing(0, 10, false);
}
