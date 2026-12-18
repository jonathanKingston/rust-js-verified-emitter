// SPDX-License-Identifier: AGPL-3.0-or-later
//! Live linked simulation and bounded geometry ABI for a generated browser.
mod creature_render;
mod floor_paint;
use super as relay;
use relay::Run;
mod station_rays;

use creature_render::{Creature, Draw, Point, Ray, Scene, Texture, View};
use station_rays::{Cabinet, Camera, Cell, Column, Level, Screen, Surface};
use std::cell::RefCell;

const W: usize = 17;
const H: usize = 15;
const FW: usize = 384;
const FH: usize = 176;
const PAD: f64 = 0.3;
const EMPTY: Cell = Cell {
    wall: true,
    raised: false,
    depth: 0.,
};

struct Frame {
    token: u32,
    sequence: u32,
    last_draw: f64,
    lift: f64,
    stamp: i32,
    cells: [[Cell; W]; H],
    columns: Vec<Column>,
    plane: Vec<f32>,
    floor: Vec<u32>,
    paint: floor_paint::Paint,
    draws: Vec<Draw>,
    step: u32,
    eye: f64,
}

fn cell(cells: &[[Cell; W]; H], x: f64, y: f64) -> Option<Cell> {
    if x < 0. || y < 0. || x >= W as f64 || y >= H as f64 {
        return None;
    }
    cells
        .get(y.floor() as usize)?
        .get(x.floor() as usize)
        .copied()
}

impl Frame {
    fn new() -> Self {
        Self {
            token: 0,
            sequence: 0,
            last_draw: 0.,
            lift: 0.,
            stamp: -1,
            cells: [[EMPTY; W]; H],
            columns: Vec::new(),
            plane: vec![f32::INFINITY; FW * FH],
            floor: vec![0; FW * FH],
            paint: floor_paint::Paint::new(),
            draws: Vec::new(),
            step: 0,
            eye: 0.43,
        }
    }

    fn open(&mut self, run: &Run, width: u32, height: u32, angle: f64, t: f64, flags: u32) -> u32 {
        self.token = 0;
        self.columns.clear();
        self.draws.clear();
        // v10 caps horizontal resolution at 1560. The independent vertical
        // guard is beyond ordinary v10 layouts, including rotated phones.
        if width == 0
            || width > 1560
            || height == 0
            || height > 8192
            || !angle.is_finite()
            || !t.is_finite()
            || t < 0.
            || flags & !7 != 0
        {
            return 0;
        }
        let Some(sequence) = self.sequence.checked_add(1) else {
            return 0;
        };
        self.sequence = sequence;
        let title = flags & 1 != 0;
        let reduced = flags & 2 != 0;
        let atlas = flags & 4 != 0;
        let flood = f64::from(run.flood());
        let water = flood * 0.235;
        // Match the preview's rounded depth-cache cadence, not live depth at
        // every pixel or every frame.
        let stamp = (flood * 120.).round() as i32;
        if stamp != self.stamp {
            for (y, row) in self.cells.iter_mut().enumerate() {
                for (x, c) in row.iter_mut().enumerate() {
                    *c = Cell {
                        wall: relay::tile(x as i32, y as i32) == 35,
                        raised: relay::raised(x as i32, y as i32) != 0,
                        depth: f64::from(run.depth(x as i32, y as i32)),
                    };
                }
            }
            self.stamp = stamp;
        }
        let (px, py) = (f64::from(run.camera_x()), f64::from(run.camera_y()));
        let target = if cell(&self.cells, px, py).is_some_and(|c| c.raised) {
            0.24
        } else {
            0.
        };
        let elapsed = if self.last_draw == 0. {
            0.
        } else {
            ((t - self.last_draw) * 0.001).clamp(0., 0.05)
        };
        self.last_draw = t;
        self.lift = if reduced || title {
            target
        } else {
            self.lift + (target - self.lift) * (elapsed * 10.).min(1.)
        };
        self.eye = 0.43 + self.lift;
        let camera = Camera {
            x: px,
            y: py,
            angle: if title { -2.39 } else { angle },
            eye: self.eye,
        };
        let screen = Screen { width, height };
        self.step = screen.step();
        let rows: [&[Cell]; H] = core::array::from_fn(|y| &self.cells[y][..]);
        let level = Level { rows: &rows };
        let cabinets: [Cabinet; 4] = core::array::from_fn(|i| {
            let i = i as u32; // The cabinet table has four entries.
            Cabinet {
                x: f64::from(relay::cabinet_x(i)),
                y: f64::from(relay::cabinet_y(i)),
                half_extent: f64::from(relay::cabinet_half(i)),
                id: i + 1,
            }
        });
        for x in (0..width).step_by(self.step as usize) {
            let Some(sample) = screen.sample(&camera, x) else {
                return 0;
            };
            self.columns.push(station_rays::cast_column(
                &level, &camera, &screen, sample, water, &cabinets,
            ));
        }
        // Shade the same visible samples that feed the sprite occlusion plane.
        self.cover_floor(screen, camera, water, if reduced { 0. } else { t * 0.001 });
        if !title && run.creature_active() != 0 {
            let fragments: Vec<Vec<creature_render::Fragment>> = self
                .columns
                .iter()
                .map(|c| {
                    c.fragments
                        .iter()
                        .map(|f| creature_render::Fragment {
                            depth: f.depth,
                            top: f.top,
                            bottom: f.bottom,
                        })
                        .collect()
                })
                .collect();
            let rays: Vec<Ray<'_>> = self
                .columns
                .iter()
                .zip(&fragments)
                .map(|(c, f)| Ray {
                    wall_depth: c.wall_depth,
                    fragments: f,
                })
                .collect();
            let (cx, cy) = (f64::from(run.creature_x()), f64::from(run.creature_y()));
            let ground = cell(&self.cells, cx, cy);
            creature_render::plan(
                &View {
                    width,
                    height,
                    horizon: screen.horizon(),
                    focal: screen.focal(),
                    eye: camera.eye,
                    water,
                    player_x: px,
                    player_y: py,
                    camera_cos: camera.angle.cos(),
                    camera_sin: camera.angle.sin(),
                    column_step: self.step,
                    floor_width: FW as u32,
                    floor_height: FH as u32,
                },
                &Scene {
                    creature: Some(Creature {
                        x: cx,
                        y: cy,
                        state: run.creature_state(),
                        depth: ground.map_or(0., |c| c.depth),
                        raised: ground.is_some_and(|c| c.raised),
                    }),
                    algae: (run.algae_active() != 0).then(|| Point {
                        x: f64::from(run.algae_x()),
                        y: f64::from(run.algae_y()),
                    }),
                    time_ms: t,
                    reduced_motion: reduced,
                    atlas_decoded: atlas,
                },
                &rays,
                &self.plane,
                |draw| self.draws.push(draw),
            );
        }
        self.token = sequence;
        sequence
    }

    fn cover_floor(&mut self, screen: Screen, cam: Camera, water: f64, clock: f64) {
        let (w, h) = (f64::from(screen.width), f64::from(screen.height));
        let (horizon, focal) = (screen.horizon(), screen.focal());
        let (co, si) = (cam.angle.cos(), cam.angle.sin());
        for j in 0..FH {
            let sy = horizon + (j as f64 + 0.5) * (h - horizon) / FH as f64;
            let fall = (sy - horizon).max(1.);
            let advance = focal / fall;
            let sweep = w / fall;
            let (mut lx, mut ly) = (
                co * advance + si * sweep * 0.5,
                si * advance - co * sweep * 0.5,
            );
            let (step_x, step_y) = (-si * sweep / FW as f64, co * sweep / FW as f64);
            for i in 0..FW {
                let (padx, pady) = (cam.x + lx * (cam.eye - PAD), cam.y + ly * (cam.eye - PAD));
                let high = cell(&self.cells, padx, pady).is_some_and(|c| c.raised);
                let (wx, wy) = (
                    cam.x + lx * (cam.eye - water),
                    cam.y + ly * (cam.eye - water),
                );
                let depth = if high || water <= 0. {
                    0.
                } else {
                    cell(&self.cells, wx, wy).map_or(0., |c| c.depth)
                };
                let cover = (depth * 3.3).clamp(0., 1.);
                let (level, point) = if high {
                    (PAD, (padx, pady))
                } else if cover > 0. {
                    (water, (wx, wy))
                } else {
                    (0., (cam.x + lx * cam.eye, cam.y + ly * cam.eye))
                };
                let dist = (cam.eye - level) * advance;
                let index =
                    (((i as f64 + 0.5) * w / FW as f64) / f64::from(self.step)).floor() as usize;
                let ray = &self.columns[index.min(self.columns.len() - 1)];
                let mut blocked = dist >= ray.wall_depth;
                if !blocked {
                    for f in ray.fragments.iter().rev() {
                        if f.depth > dist + 0.001 {
                            break;
                        }
                        if sy >= f.top && sy < f.bottom {
                            blocked = true;
                            break;
                        }
                    }
                }
                self.plane[j * FW + i] = if blocked { f32::INFINITY } else { dist as f32 };
                self.floor[j * FW + i] = if blocked {
                    0
                } else {
                    self.paint.rgba(
                        point,
                        dist,
                        high,
                        cover,
                        clock,
                        |x, y| cell(&self.cells, x, y).is_some_and(|c| c.raised),
                        |x, y| cell(&self.cells, x, y).map_or(0., |c| c.depth),
                    )
                };
                lx += step_x;
                ly += step_y;
            }
        }
    }

    fn valid(&self, token: u32) -> bool {
        token != 0 && token == self.token
    }
}

thread_local! { static FRAME: RefCell<Frame> = RefCell::new(Frame::new()); }

/// Packed little-endian RGBA; invalid/stale/out-of-bounds reads return transparent black.
#[unsafe(no_mangle)]
pub extern "C" fn render_floor_rgba(token: u32, i: u32) -> u32 {
    FRAME.with_borrow(|f| {
        if f.valid(token) {
            f.floor.get(i as usize).copied().unwrap_or(0)
        } else {
            0
        }
    })
}

/// Begin one read-only geometry frame. Flag bits: title, reduced motion, atlas.
#[unsafe(no_mangle)]
pub extern "C" fn render_frame_open(w: u32, h: u32, angle: f64, t: f64, flags: u32) -> u32 {
    relay::wasm_abi::with_run(|run| FRAME.with_borrow_mut(|f| f.open(run, w, h, angle, t, flags)))
}
#[unsafe(no_mangle)]
pub extern "C" fn render_column_count(token: u32) -> u32 {
    FRAME.with_borrow(|f| {
        if f.valid(token) {
            f.columns.len() as u32
        } else {
            0
        }
    })
}
/// Raster x, wall top/height, depth, cell x/y, side, u, raw hit.
#[unsafe(no_mangle)]
pub extern "C" fn render_column_value(token: u32, index: u32, field: u32) -> f64 {
    FRAME.with_borrow(|f| {
        if !f.valid(token) {
            return f64::NAN;
        }
        let Some(c) = f.columns.get(index as usize) else {
            return f64::NAN;
        };
        match field {
            0 => f64::from(index * f.step),
            1 => c.wall_top,
            2 => c.wall_height,
            3 => c.wall_depth,
            4 => f64::from(c.wall.x),
            5 => f64::from(c.wall.y),
            6 => f64::from(c.wall.side),
            7 => c.wall.u,
            8 => c.wall.distance,
            _ => f64::NAN,
        }
    })
}
#[unsafe(no_mangle)]
pub extern "C" fn render_fragment_count(token: u32, column: u32) -> u32 {
    FRAME.with_borrow(|f| {
        if f.valid(token) {
            f.columns
                .get(column as usize)
                .map_or(0, |c| c.fragments.len() as u32)
        } else {
            0
        }
    })
}
/// Kind, depth, scale, top, bottom, side, u, cabinet index or -1, raw hit.
#[unsafe(no_mangle)]
pub extern "C" fn render_fragment_value(token: u32, col: u32, index: u32, field: u32) -> f64 {
    FRAME.with_borrow(|f| {
        if !f.valid(token) {
            return f64::NAN;
        }
        let Some(x) = f
            .columns
            .get(col as usize)
            .and_then(|c| c.fragments.get(index as usize))
        else {
            return f64::NAN;
        };
        let (k, s, u, i, h) = match x.surface {
            Surface::Riser(r) => (0., r.side, r.u, -1., r.distance),
            Surface::Cabinet { index, hit } => (1., hit.side, hit.u, index as f64, hit.distance),
        };
        match field {
            0 => k,
            1 => x.depth,
            2 => x.scale,
            3 => x.top,
            4 => x.bottom,
            5 => f64::from(s),
            6 => u,
            7 => i,
            8 => h,
            _ => f64::NAN,
        }
    })
}
#[unsafe(no_mangle)]
pub extern "C" fn render_creature_count(token: u32) -> u32 {
    FRAME.with_borrow(|f| {
        if f.valid(token) {
            f.draws.len() as u32
        } else {
            0
        }
    })
}
/// Texture, pose, frame, alpha, source x/y/w/h and destination x/y/w/h.
#[unsafe(no_mangle)]
pub extern "C" fn render_creature_value(token: u32, index: u32, field: u32) -> f64 {
    FRAME.with_borrow(|f| {
        if !f.valid(token) {
            return f64::NAN;
        }
        let Some(d) = f.draws.get(index as usize) else {
            return f64::NAN;
        };
        let (kind, pose, frame) = match d.texture {
            Texture::Creature { pose, frame } => (0., pose, frame),
            Texture::AlgaeClump => (1., 0, 0),
        };
        match field {
            0 => kind,
            1 => f64::from(pose),
            2 => f64::from(frame),
            3 => d.alpha,
            4 => d.source.x,
            5 => d.source.y,
            6 => d.source.w,
            7 => d.source.h,
            8 => d.destination.x,
            9 => d.destination.y,
            10 => d.destination.w,
            11 => d.destination.h,
            _ => f64::NAN,
        }
    })
}

#[cfg(feature = "render-probe")]
#[unsafe(no_mangle)]
pub extern "C" fn render_probe_floor_depth(token: u32, i: u32) -> f32 {
    FRAME.with_borrow(|f| {
        if f.valid(token) {
            f.plane.get(i as usize).copied().unwrap_or(f32::NAN)
        } else {
            f32::NAN
        }
    })
}
