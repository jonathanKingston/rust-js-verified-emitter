// SPDX-License-Identifier: AGPL-3.0-or-later
//! v10 Silt Relay wall, raised floor, and cabinet column geometry.
//! The floor and sprite planners must consume the same resulting intervals.

#[path = "station_projection.rs"]
mod station_projection;
use station_projection::{column_depth, screen_y, wall_scale};

const PAD_HEIGHT: f64 = 0.30;
const FOV: f64 = core::f64::consts::PI / 2.7;

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Cell {
    pub wall: bool,
    pub raised: bool,
    pub depth: f64,
}

pub struct Level<'a> {
    pub rows: &'a [&'a [Cell]],
}

impl Level<'_> {
    fn cell(&self, x: i32, y: i32) -> Option<Cell> {
        self.rows.get(y as usize)?.get(x as usize).copied()
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Camera {
    pub x: f64,
    pub y: f64,
    pub angle: f64,
    pub eye: f64,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Screen {
    pub width: u32,
    pub height: u32,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ColumnSample {
    pub direction: f64,
    pub projection: f64,
    pub vx: f64,
    pub vy: f64,
}

impl Screen {
    pub fn horizon(&self) -> f64 {
        f64::from(self.height) * 0.47
    }

    pub fn focal(&self) -> f64 {
        f64::from(self.width) / (2. * (FOV / 2.).tan())
    }

    pub fn step(&self) -> u32 {
        if self.width > 1000 { 3 } else { 2 }
    }

    pub fn sample(&self, camera: &Camera, x: u32) -> Option<ColumnSample> {
        if x >= self.width || self.height == 0 {
            return None;
        }
        let w = f64::from(self.width);
        let center = (f64::from(x) + f64::from(self.step()) * 0.5).min(w - 0.5);
        let shift = ((center - w / 2.) / self.focal()).atan();
        let direction = camera.angle + shift;
        Some(ColumnSample {
            direction,
            projection: shift.cos(),
            vx: direction.cos(),
            vy: direction.sin(),
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RiserHit {
    pub distance: f64,
    pub wet: bool,
    pub u: f64,
    pub side: u32,
}

#[derive(Debug, PartialEq)]
pub struct WallRay {
    pub x: i32,
    pub y: i32,
    pub distance: f64,
    pub side: u32,
    pub u: f64,
    pub risers: Vec<RiserHit>,
}

/// An out-of-range cell is solid, and a tie steps Y before X, as in v10.
/// A ray starting on a raised tile does not invent an entering face.
pub fn cast_wall(level: &Level<'_>, camera: &Camera, vx: f64, vy: f64) -> WallRay {
    let mut x = camera.x.floor() as i32;
    let mut y = camera.y.floor() as i32;
    let mut distance = 0.;
    let mut side = 0;
    let sx = if vx < 0. { -1 } else { 1 };
    let sy = if vy < 0. { -1 } else { 1 };
    let dx = (1. / vx).abs();
    let dy = (1. / vy).abs();
    let ix = f64::from(x);
    let iy = f64::from(y);
    let mut a = (if vx < 0. {
        camera.x - ix
    } else {
        ix + 1. - camera.x
    }) * dx;
    let mut b = (if vy < 0. {
        camera.y - iy
    } else {
        iy + 1. - camera.y
    }) * dy;
    let mut risers = Vec::new();
    for _ in 0..55 {
        let (old_x, old_y) = (x, y);
        if a < b {
            distance = a;
            a += dx;
            x += sx;
            side = 0;
        } else {
            distance = b;
            b += dy;
            y += sy;
            side = 1;
        }
        let Some(cell) = level.cell(x, y) else { break };
        if cell.wall {
            break;
        }
        let previous = level.cell(old_x, old_y);
        if cell.raised && !previous.is_some_and(|cell| cell.raised) {
            risers.push(RiserHit {
                distance,
                wet: previous.is_some_and(|cell| cell.depth > 0.012),
                u: hit_u(camera, vx, vy, side, distance),
                side,
            });
        }
    }
    WallRay {
        x,
        y,
        distance,
        side,
        u: hit_u(camera, vx, vy, side, distance),
        risers,
    }
}

fn hit_u(camera: &Camera, vx: f64, vy: f64, side: u32, distance: f64) -> f64 {
    let coordinate = if side == 1 {
        camera.x + vx * distance
    } else {
        camera.y + vy * distance
    };
    coordinate - coordinate.floor()
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Cabinet {
    pub x: f64,
    pub y: f64,
    pub half_extent: f64,
    /// Lift is id 4, whose v10 cabinet height is 0.88 instead of 0.63.
    pub id: u32,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CabinetHit {
    pub distance: f64,
    pub u: f64,
    pub side: u32,
}

pub fn cast_cabinet(camera: &Camera, vx: f64, vy: f64, o: Cabinet) -> Option<CabinetHit> {
    let mut enter = f64::NEG_INFINITY;
    let mut exit = f64::INFINITY;
    let mut side = 0;
    let mut sign = 0.;
    for (axis, (p, v, c)) in [(camera.x, vx, o.x), (camera.y, vy, o.y)]
        .into_iter()
        .enumerate()
    {
        if v.abs() < 1e-8 {
            if (p - c).abs() > o.half_extent {
                return None;
            }
            continue;
        }
        let a = (c - o.half_extent - p) / v;
        let b = (c + o.half_extent - p) / v;
        let near = a.min(b);
        if near > enter {
            enter = near;
            side = axis as u32;
            sign = if v > 0. { -1. } else { 1. };
        }
        exit = exit.min(a.max(b));
    }
    if enter < 0. || enter > exit {
        return None;
    }
    let u = if side == 1 {
        camera.x + enter * vx - o.x
    } else {
        camera.y + enter * vy - o.y
    };
    Some(CabinetHit {
        distance: enter,
        u: (sign * (if side == 1 { u } else { -u }) / (2. * o.half_extent) + 0.5).clamp(0., 0.9999),
        side,
    })
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Surface {
    Riser(RiserHit),
    Cabinet { index: usize, hit: CabinetHit },
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Fragment {
    pub depth: f64,
    pub scale: f64,
    pub top: f64,
    pub bottom: f64,
    pub surface: Surface,
}

#[derive(Debug, PartialEq)]
pub struct Column {
    pub wall: WallRay,
    pub sample: ColumnSample,
    pub wall_depth: f64,
    pub wall_top: f64,
    pub wall_height: f64,
    pub fragments: Vec<Fragment>,
}

pub fn cast_column(
    level: &Level<'_>,
    camera: &Camera,
    screen: &Screen,
    sample: ColumnSample,
    water: f64,
    cabinets: &[Cabinet],
) -> Column {
    let wall = cast_wall(level, camera, sample.vx, sample.vy);
    let focal = screen.focal();
    let horizon = screen.horizon();
    let height = f64::from(screen.height);
    let wall_depth = column_depth(wall.distance, sample.projection);
    let wall_height = wall_scale(height, focal, wall_depth);
    let wall_top = screen_y(horizon, camera.eye, 1., wall_height);
    let mut fragments = Vec::new();

    for &hit in &wall.risers {
        let depth = column_depth(hit.distance, sample.projection);
        let scale = focal / depth;
        let top = screen_y(horizon, camera.eye, PAD_HEIGHT, scale);
        let bottom = screen_y(horizon, camera.eye, if hit.wet { water } else { 0. }, scale);
        if top < height && bottom > 0. {
            fragments.push(Fragment {
                depth,
                scale,
                top,
                bottom,
                surface: Surface::Riser(hit),
            });
        }
    }
    for (index, &cabinet) in cabinets.iter().enumerate() {
        let Some(hit) = cast_cabinet(camera, sample.vx, sample.vy, cabinet) else {
            continue;
        };
        if hit.distance >= wall.distance {
            continue;
        }
        let depth = column_depth(hit.distance, sample.projection);
        let scale = focal / depth;
        let raised = level
            .cell(cabinet.x.floor() as i32, cabinet.y.floor() as i32)
            .is_some_and(|cell| cell.raised);
        let bottom = screen_y(
            horizon,
            camera.eye,
            if raised { PAD_HEIGHT } else { 0. },
            scale,
        );
        let top = bottom - scale * if cabinet.id == 4 { 0.88 } else { 0.63 };
        if top < height && bottom > 0. {
            fragments.push(Fragment {
                depth,
                scale,
                top,
                bottom,
                surface: Surface::Cabinet { index, hit },
            });
        }
    }

    // Use one stable back-to-front order: equal-depth risers precede cabinets.
    // Pass these exact intervals to the floor and creature occlusion planners.
    fragments.sort_by(|a, b| b.depth.total_cmp(&a.depth));
    Column {
        wall,
        sample,
        wall_depth,
        wall_top,
        wall_height,
        fragments,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const WALL: Cell = Cell {
        wall: true,
        raised: false,
        depth: 0.,
    };
    const WET: Cell = Cell {
        wall: false,
        raised: false,
        depth: 0.6,
    };
    const PAD: Cell = Cell {
        wall: false,
        raised: true,
        depth: 0.,
    };

    #[test]
    fn entering_one_contiguous_pad_produces_only_its_near_face() {
        let row = [WALL, WET, PAD, PAD, WALL];
        let level = Level { rows: &[&row] };
        let camera = Camera {
            x: 1.5,
            y: 0.5,
            angle: 0.,
            eye: 0.43,
        };
        let ray = cast_wall(&level, &camera, 1., 0.);
        assert_eq!((ray.x, ray.y, ray.distance), (4, 0, 2.5));
        assert_eq!(
            ray.risers,
            vec![RiserHit {
                distance: 0.5,
                wet: true,
                u: 0.5,
                side: 0
            }]
        );
        let screen = Screen {
            width: 100,
            height: 72,
        };
        let sample = ColumnSample {
            direction: 0.,
            projection: 1.,
            vx: 1.,
            vy: 0.,
        };
        let cabinet = Cabinet {
            x: 2.2,
            y: 0.5,
            half_extent: 0.2,
            id: 4,
        };
        let c = cast_column(&level, &camera, &screen, sample, 0.21, &[cabinet]);
        // An equal-distance cabinet remains after the riser in stable order.
        assert_eq!(c.fragments.len(), 2);
        assert!(matches!(c.fragments[0].surface, Surface::Riser(_)));
        assert!(matches!(c.fragments[1].surface, Surface::Cabinet { .. }));
        assert_eq!(c.fragments[0].depth, c.fragments[1].depth);
        assert!(c.fragments[1].bottom < c.fragments[0].bottom);
    }

    #[test]
    fn a_grid_corner_tie_steps_y_and_ragged_missing_cells_are_walls() {
        let row = [WET, WET];
        let level = Level { rows: &[&row, &[]] };
        let camera = Camera {
            x: 0.5,
            y: 0.5,
            angle: 0.,
            eye: 0.43,
        };
        let ray = cast_wall(&level, &camera, 1., 1.);
        assert_eq!(
            (ray.x, ray.y, ray.side, ray.distance, ray.u),
            (0, 1, 1, 0.5, 0.)
        );
        assert!(ray.risers.is_empty());
    }

    #[test]
    fn cabinet_hits_refuse_inside_or_parallel_outside_and_walls_hide_later_hits() {
        let row = [WET, WET, WALL, WET];
        let level = Level { rows: &[&row] };
        let camera = Camera {
            x: 1.5,
            y: 0.5,
            angle: 0.,
            eye: 0.43,
        };
        let inside = Cabinet {
            x: 1.5,
            y: 0.5,
            half_extent: 0.2,
            id: 1,
        };
        let outside = Cabinet {
            x: 1.5,
            y: 0.85,
            half_extent: 0.1,
            id: 1,
        };
        let behind = Cabinet {
            x: 2.55,
            y: 0.5,
            half_extent: 0.1,
            id: 2,
        };
        assert!(cast_cabinet(&camera, 1., 0., inside).is_none());
        assert!(cast_cabinet(&camera, 1., 0., outside).is_none());
        assert!(cast_cabinet(&camera, 1., 0., behind).is_some());
        let screen = Screen {
            width: 100,
            height: 100,
        };
        let sample = ColumnSample {
            direction: 0.,
            projection: 1.,
            vx: 1.,
            vy: 0.,
        };
        assert!(
            cast_column(&level, &camera, &screen, sample, 0.0, &[behind])
                .fragments
                .is_empty()
        );
        assert!(screen.sample(&camera, 100).is_none());
    }
}
