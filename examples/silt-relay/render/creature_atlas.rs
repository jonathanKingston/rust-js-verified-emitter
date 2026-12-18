// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scalar adapter for the exact v10 Silt Relay atlas geometry.

pub(crate) fn atlas_pose_entry(pose: u32, coord: u32) -> f64 {
    if pose >= 4 || coord >= 6 {
        return -1.;
    }
    match pose * 6 + coord {
        0 => 108.,
        1 => 8.,
        2 => 504.,
        3 => 573.,
        4 => 306.,
        5 => 568.,
        6 => 688.,
        7 => 3.,
        8 => 1232.,
        9 => 574.,
        10 => 945.,
        11 => 569.,
        12 => 64.,
        13 => 581.,
        14 => 608.,
        15 => 1213.,
        16 => 342.,
        17 => 1207.,
        18 => 755.,
        19 => 626.,
        20 => 1207.,
        21 => 1213.,
        22 => 981.,
        _ => 1207.,
    }
}
/// Select one coordinate from the crop rectangle (0–3) or the already-scaled
/// destination rectangle (4–7). A negative sentinel refuses unknown input.
pub fn atlas_coordinate(pose: u32, frame: u32, coordinate: u32) -> f64 {
    if pose >= 4 || (pose != 0 && frame != 0) || frame >= 4 || coordinate >= 8 {
        return -1.;
    }
    let l = atlas_pose_entry(pose, 0);
    let t = atlas_pose_entry(pose, 1);
    let r = atlas_pose_entry(pose, 2);
    let b = atlas_pose_entry(pose, 3);
    let c = atlas_pose_entry(pose, 4);
    let f = atlas_pose_entry(pose, 5);
    let step = if frame == 1 {
        -1.
    } else if frame == 3 {
        1.
    } else {
        0.
    };
    let abs_step = if step < 0. { -step } else { step };
    let sx = 0.70;
    let sy = 0.82 * (1. - abs_step * 0.012);
    match coordinate {
        0 => l,
        1 => t,
        2 => r - l,
        3 => b - t,
        4 => 208. + (l - c) * sx + step * 6.,
        5 => 509. + (t - f) * sy,
        6 => (r - l) * sx,
        _ => (b - t) * sy,
    }
}
