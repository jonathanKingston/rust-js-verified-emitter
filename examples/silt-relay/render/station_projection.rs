// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scalar projection math shared by the native column planner and Vetch.

/// The calling frame supplies finite positive focal length and a finite ray hit.
pub fn column_depth(hit: f64, projection: f64) -> f64 {
    let z = hit * projection;
    if z < 0.045 { 0.045 } else { z }
}

pub fn screen_y(horizon: f64, eye: f64, level: f64, scale: f64) -> f64 {
    horizon + (eye - level) * scale
}

pub fn wall_scale(screen_height: f64, focal: f64, z: f64) -> f64 {
    let high = screen_height * 3.;
    let scale = focal / z;
    if high < scale { high } else { scale }
}
