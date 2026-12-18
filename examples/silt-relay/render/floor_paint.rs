// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pixel shader for the station floor, with sampling and occlusion shared by the frame.
pub struct Paint {
    waves: [f32; 4096],
    grain: [f32; 4096],
}

impl Paint {
    pub fn new() -> Self {
        Self {
            waves: core::array::from_fn(|i| {
                (i as f64 * core::f64::consts::PI / 2048.).sin() as f32
            }),
            grain: core::array::from_fn(|i| {
                let x = (i % 64 + 79) as u32;
                let y = (i / 64 + 117) as u32;
                let h = x.wrapping_mul(797381969) ^ y.wrapping_mul(13384949);
                let h = (h ^ (h >> 13)).wrapping_mul(1597334677);
                (f64::from(h) / f64::from(u32::MAX)) as f32
            }),
        }
    }

    fn wave(&self, p: f64) -> f64 {
        let i = (p * 651.8986469).floor().rem_euclid(4096.) as usize;
        f64::from(self.waves[i])
    }

    pub fn rgba(
        &self,
        (x, y): (f64, f64),
        dist: f64,
        high: bool,
        cover: f64,
        clock: f64,
        pad: impl Fn(f64, f64) -> bool,
        depth: impl Fn(f64, f64) -> f64,
    ) -> u32 {
        let (mx, my) = (x.floor(), y.floor());
        let darkness = (1.11 / (1. + dist * 0.26)).clamp(0.15, 0.9);
        let grazing = 1. - (0.46 / dist).clamp(0., 1.);
        let fresnel = grazing * grazing * grazing;
        let detail = (1.2 - dist * 0.095).clamp(0., 1.);
        let (mut u, mut v, mut nx, mut ny, mut k) = (x - mx, y - my, 0., 0., 0.);
        if cover > 0. {
            let a = 3.1 * x + 7.8 * y - clock * 2.2;
            let b = 9.8 * x - 3.4 * y + clock * 1.52;
            let c = 15.3 * x + 9.1 * y - clock * 3.6;
            let offset = core::f64::consts::PI * 0.5;
            let (wa, wb, wc) = (
                self.wave(a + offset),
                self.wave(b + offset),
                self.wave(c + offset),
            );
            nx = 0.46 * wa + 0.44 * wb + 0.10 * wc;
            ny = 0.54 * wa - 0.26 * wb + 0.20 * wc;
            let lens = 0.052 * cover * detail;
            u = (u + nx * lens).clamp(0., 0.999);
            v = (v + ny * lens).clamp(0., 0.999);
            k = 0.56 * self.wave(a) + 0.28 * self.wave(b) + 0.16 * self.wave(c);
        }
        let grout = dist < 10. && (u < 0.025 || v < 0.025);
        let line = dist < 10. && (u > 0.94 || v > 0.94);
        let grain = f64::from(
            self.grain[((u * 64.).floor() as usize & 63) + ((v * 64.).floor() as usize & 63) * 64],
        ) - 0.5;
        let rail = high
            && dist < 12.
            && ((u < 0.11 && !pad(mx - 1., my))
                || (u > 0.89 && !pad(mx + 1., my))
                || (v < 0.10 && !pad(mx, my - 1.))
                || (v > 0.90 && !pad(mx, my + 1.)));
        let ink = if grout {
            -0.20
        } else if line {
            0.087
        } else {
            0.
        } + if (mx + my).rem_euclid(2.) == 1. {
            0.055
        } else {
            -0.04
        } + grain * 0.22;
        let grate = if high && dist < 7. {
            if (u * 22.).floor() as usize & 1 == 0 {
                5.
            } else {
                -7.
            }
        } else {
            0.
        };
        let mut r = (64. + 48. * ink + grate) * darkness;
        let mut g = (52. + 45. * ink + grate) * darkness;
        let mut b = (59. + 58. * ink + grate) * darkness;
        if cover > 0. {
            let rolling = (0.47 + nx * 0.26 - ny * 0.21).clamp(0., 1.);
            let slick = ((rolling - 0.43) * 2.2).clamp(0., 1.);
            let glint = slick * slick * slick * slick * detail;
            let reflection = 0.5 + 0.5 * self.wave((x + nx * 0.24) * 1.3 + (y + ny * 0.20) * 2.6);
            let light = fresnel * (0.18 + 0.33 * reflection) + 0.18 * rolling + 0.52 * glint;
            let tint = cover * (0.29 + 0.42 * fresnel);
            let fizz = cover * detail * ((k - 0.46) * 1.3).clamp(0., 0.6);
            r = r * (1. - tint) + cover * (9. + 45. * light + 17. * fizz);
            g = g * (1. - tint) + cover * (21. + 111. * light + 38. * fizz);
            b = b * (1. - tint) + cover * (25. + 125. * light + 39. * fizz);
            let shore = (u < 0.08 && depth(mx - 1., my) < 0.025)
                || (u > 0.92 && depth(mx + 1., my) < 0.025)
                || (v < 0.08 && depth(mx, my - 1.) < 0.025)
                || (v > 0.92 && depth(mx, my + 1.) < 0.025);
            if shore {
                let foam = cover * detail * ((k + 0.22) * 0.52).clamp(0., 0.46);
                r += foam * 49.;
                g += foam * 90.;
                b += foam * 79.;
            }
        }
        if rail {
            let stripe = if ((x + y) * 12.).floor().rem_euclid(2.) == 1. {
                1.
            } else {
                0.28
            };
            r += 124. * stripe * darkness;
            g += 82. * stripe * darkness;
            b += 30. * stripe * darkness;
        }
        u32::from_le_bytes([color_channel(r), color_channel(g), color_channel(b), 255])
    }
}

// Uint8ClampedArray conversion: unlike Rust's round(), half goes to even.
fn color_channel(value: f64) -> u8 {
    value.clamp(0., 255.).round_ties_even() as u8
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn channel_ties_and_saturation_match_image_data() {
        for (value, want) in [
            (-1., 0),
            (0.5, 0),
            (1.5, 2),
            (2.5, 2),
            (2.51, 3),
            (254.5, 254),
            (999., 255),
            (f64::NAN, 0),
        ] {
            assert_eq!(color_channel(value), want);
        }
    }

    #[test]
    fn wave_indices_wrap_in_both_directions() {
        let paint = Paint::new();
        let bin = 1. / 651.8986469;
        assert_eq!(paint.wave(-0.5 * bin), f64::from(paint.waves[4095]));
        assert_eq!(paint.wave(4096.5 * bin), f64::from(paint.waves[0]));
    }
}
