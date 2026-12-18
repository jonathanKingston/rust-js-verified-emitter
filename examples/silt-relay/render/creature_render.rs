// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pure v10 creature sprite geometry and depth-clipped strip planning.
//! Canvas rendering, atlas decode, procedural art and the simulation stay separate.

#[path = "creature_atlas.rs"]
mod creature_atlas;

pub const ATLAS_WIDTH: u32 = 1278;
pub const ATLAS_HEIGHT: u32 = 1230;
pub const ATLAS_FRAME_WIDTH: u32 = 416;
pub const ATLAS_FRAME_HEIGHT: u32 = 520;

const PAD_HEIGHT: f64 = 0.30;
const OCCLUSION_EPSILON: f64 = 0.012;

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq)]
pub struct Rect {
    pub x: f64,
    pub y: f64,
    pub w: f64,
    pub h: f64,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq)]
pub enum Texture {
    Creature { pose: u32, frame: u32 },
    AlgaeClump,
}

#[cfg_attr(test, derive(Debug))]
#[derive(Clone, Copy, PartialEq)]
pub struct Draw {
    pub texture: Texture,
    pub alpha: f64,
    pub source: Rect,
    pub destination: Rect,
}

/// The second and fourth walk slots move left and right respectively. The
/// original frame table duplicates the neutral frame in slots one and three.
pub(crate) fn atlas_frame(pose: u32, frame: u32) -> Option<(Rect, Rect)> {
    let x = creature_atlas::atlas_coordinate(pose, frame, 0);
    if x < 0. {
        return None;
    }
    Some((
        Rect {
            x,
            y: creature_atlas::atlas_coordinate(pose, frame, 1),
            w: creature_atlas::atlas_coordinate(pose, frame, 2),
            h: creature_atlas::atlas_coordinate(pose, frame, 3),
        },
        Rect {
            x: creature_atlas::atlas_coordinate(pose, frame, 4),
            y: creature_atlas::atlas_coordinate(pose, frame, 5),
            w: creature_atlas::atlas_coordinate(pose, frame, 6),
            h: creature_atlas::atlas_coordinate(pose, frame, 7),
        },
    ))
}

/// Raster inputs from the wall/floor pass; the screen origin is the top left.
/// The calling frame computes the same camera sine/cosine as its ray caster.
pub struct View {
    pub width: u32,
    pub height: u32,
    pub horizon: f64,
    pub focal: f64,
    pub eye: f64,
    pub water: f64,
    pub player_x: f64,
    pub player_y: f64,
    pub camera_cos: f64,
    pub camera_sin: f64,
    pub column_step: u32,
    pub floor_width: u32,
    pub floor_height: u32,
}

#[derive(Clone, Copy)]
pub struct Creature {
    pub x: f64,
    pub y: f64,
    pub state: u32,
    /// Values at the creature's integer tile, sampled by the game.
    pub depth: f64,
    pub raised: bool,
}

#[derive(Clone, Copy)]
pub struct Point {
    pub x: f64,
    pub y: f64,
}

#[derive(Clone, Copy)]
pub struct Fragment {
    pub depth: f64,
    pub top: f64,
    pub bottom: f64,
}

#[derive(Clone, Copy)]
pub struct Ray<'a> {
    pub wall_depth: f64,
    pub fragments: &'a [Fragment],
}

#[derive(Clone, Copy)]
struct Actor {
    texture: Texture,
    left: f64,
    right: f64,
    top: f64,
    bottom: f64,
    depth: f64,
    alpha: f64,
}

fn walk_texture(state: u32, time_ms: f64, reduced_motion: bool) -> Texture {
    let pose = if state <= 3 { state } else { 0 };
    let frame = if pose != 0 || reduced_motion {
        0
    } else {
        ((time_ms / 184.).floor() % 4.) as u32
    };
    Texture::Creature { pose, frame }
}

fn project(view: &View, x: f64, y: f64) -> Option<(f64, f64, f64)> {
    let dx = x - view.player_x;
    let dy = y - view.player_y;
    let z = dx * view.camera_cos + dy * view.camera_sin;
    if z <= 0.14 {
        return None;
    }
    Some((
        f64::from(view.width) / 2.
            + view.focal * (-dx * view.camera_sin + dy * view.camera_cos) / z,
        view.focal / z,
        z,
    ))
}

fn y_at(view: &View, level: f64, scale: f64) -> f64 {
    view.horizon + (view.eye - level) * scale
}

fn creature_actor(view: &View, c: Creature, time_ms: f64, reduced_motion: bool) -> Option<Actor> {
    let (mid, scale, depth) = project(view, c.x, c.y)?;
    let ground = if c.raised {
        PAD_HEIGHT
    } else if c.depth > 0.012 {
        view.water - 0.035
    } else {
        0.
    };
    let feet = y_at(view, ground, scale);
    let width = scale * if c.state == 1 { 0.70 } else { 0.64 };
    let height = scale * 0.96;
    Some(Actor {
        texture: walk_texture(c.state, time_ms, reduced_motion),
        left: mid - width / 2.,
        right: mid + width / 2.,
        top: feet - height,
        bottom: feet,
        depth,
        alpha: (1.09 - 0.055 * (view.focal / scale)).clamp(0.38, 0.96),
    })
}

fn algae_actor(view: &View, algae: Point) -> Option<Actor> {
    let (mid, scale, depth) = project(view, algae.x, algae.y)?;
    let center = y_at(view, view.water + 0.35, scale);
    let radius = (scale * 0.086).max(3.);
    Some(Actor {
        texture: Texture::AlgaeClump,
        left: mid - radius,
        right: mid + radius,
        top: center - radius,
        bottom: center + radius,
        depth,
        alpha: 1.,
    })
}

/// Emit consecutive visible vertical strips in back-to-front order. The
/// successful atlas and the procedural fallback use different texture sizes.
/// A missing creature models the v10 inactive condition (including algae).
pub struct Scene {
    pub creature: Option<Creature>,
    pub algae: Option<Point>,
    pub time_ms: f64,
    pub reduced_motion: bool,
    pub atlas_decoded: bool,
}

pub(crate) fn plan(
    view: &View,
    scene: &Scene,
    rays: &[Ray<'_>],
    floor_depth: &[f32],
    mut emit: impl FnMut(Draw),
) {
    let Some(creature) = scene.creature else {
        return;
    };
    if view.column_step == 0 || view.floor_width == 0 || view.width == 0 || view.height == 0 {
        return;
    }
    let mut actors = [
        creature_actor(view, creature, scene.time_ms, scene.reduced_motion),
        scene.algae.and_then(|point| algae_actor(view, point)),
    ];
    // JavaScript's stable sort retains creature-first order at equal depth.
    if let [Some(first), Some(second)] = actors {
        if second.depth > first.depth {
            actors.swap(0, 1);
        }
    }
    for actor in actors.into_iter().flatten() {
        if actor.right > 0.
            && actor.left < f64::from(view.width)
            && actor.top < f64::from(view.height)
            && actor.bottom > 0.
        {
            strips(
                view,
                actor,
                scene.atlas_decoded,
                rays,
                floor_depth,
                &mut emit,
            );
        }
    }
}

fn strips(
    view: &View,
    actor: Actor,
    atlas_decoded: bool,
    rays: &[Ray<'_>],
    floor_depth: &[f32],
    emit: &mut impl FnMut(Draw),
) {
    let height = actor.bottom - actor.top;
    let width = actor.right - actor.left;
    let bottom = f64::from(view.height).min(actor.bottom.ceil()) as u32;
    let step = f64::from(view.column_step);
    let canvas_w = f64::from(view.width);
    let canvas_h = f64::from(view.height);
    let x_end = canvas_w.min(actor.right);
    let floor_width = f64::from(view.floor_width);
    let floor_height = f64::from(view.floor_height);
    let (texture_w, texture_h) = match actor.texture {
        Texture::Creature { .. } if atlas_decoded => {
            (f64::from(ATLAS_FRAME_WIDTH), f64::from(ATLAS_FRAME_HEIGHT))
        }
        Texture::Creature { .. } => (208., 260.),
        Texture::AlgaeClump => (80., 80.),
    };
    let mut x = (actor.left / step).ceil().max(0.) * step;
    while x < x_end {
        let Some(ray) = rays.get((x / step).floor() as usize) else {
            x += step;
            continue;
        };
        if actor.depth >= ray.wall_depth {
            x += step;
            continue;
        }
        let tx = (((x + step * 0.5 - actor.left) / width).clamp(0., 0.999) * texture_w).floor();
        let plane_x = (floor_width - 1.).min(((x + step * 0.5) * floor_width / canvas_w).floor());
        let mut flush = |start: u32, end: u32| {
            let sy = f64::from(start);
            let span = f64::from(end - start);
            emit(Draw {
                texture: actor.texture,
                alpha: actor.alpha,
                source: Rect {
                    x: tx,
                    y: (sy - actor.top) / height * texture_h,
                    w: 1.,
                    h: span / height * texture_h,
                },
                destination: Rect {
                    x,
                    y: sy,
                    w: step,
                    h: span,
                },
            });
        };
        let mut start = None;
        for y in actor.top.ceil().max(0.) as u32..bottom {
            let screen_y = f64::from(y) + 0.5;
            let row =
                ((screen_y - view.horizon) * floor_height / (canvas_h - view.horizon)).floor();
            let threshold = actor.depth - OCCLUSION_EPSILON;
            let floor_hides = row >= 0.
                && row < floor_height
                && floor_depth
                    .get((row * floor_width + plane_x) as usize)
                    .is_some_and(|depth| f64::from(*depth) < threshold);
            let solid_hides = ray.fragments.iter().any(|fragment| {
                fragment.depth < threshold && screen_y >= fragment.top && screen_y < fragment.bottom
            });
            if floor_hides || solid_hides {
                if let Some(i) = start.take() {
                    flush(i, y);
                }
            } else if start.is_none() {
                start = Some(y);
            }
        }
        if let Some(i) = start {
            flush(i, bottom);
        }
        x += step;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn atlas_slots_keep_the_foot_baseline_and_refuse_unknown_slots() {
        for (pose, count) in [(0, 4), (1, 1), (2, 1), (3, 1)] {
            for frame in 0..count {
                let (src, dest) = atlas_frame(pose, frame).unwrap();
                assert!(src.x + src.w <= f64::from(ATLAS_WIDTH));
                assert!(src.y + src.h <= f64::from(ATLAS_HEIGHT));
                let feet = creature_atlas::atlas_pose_entry(pose, 5);
                let sy = dest.h / src.h;
                assert!((dest.y + (feet - src.y) * sy - 509.).abs() < 1e-12);
            }
            assert_eq!(atlas_frame(pose, count), None);
        }
        assert_eq!(atlas_frame(4, 0), None);
        assert_eq!(atlas_frame(0, 0), atlas_frame(0, 2));
    }

    fn fixture() -> (View, Scene) {
        (
            View {
                width: 120,
                height: 100,
                horizon: 47.,
                focal: 90.,
                eye: 0.53,
                water: 0.2,
                player_x: 1.5,
                player_y: 1.5,
                camera_cos: 1.,
                camera_sin: 0.,
                column_step: 2,
                floor_width: 384,
                floor_height: 176,
            },
            Scene {
                creature: Some(Creature {
                    x: 3.75,
                    y: 1.5,
                    state: 0,
                    raised: false,
                    depth: 0.1,
                }),
                algae: Some(Point { x: 3.75, y: 1.5 }),
                time_ms: 184.,
                reduced_motion: false,
                atlas_decoded: true,
            },
        )
    }

    #[test]
    fn equal_depth_keeps_creature_first_and_reduced_motion_uses_neutral() {
        let (view, mut scene) = fixture();
        let rays = [Ray {
            wall_depth: 99.,
            fragments: &[],
        }; 60];
        let mut draws = Vec::new();
        plan(&view, &scene, &rays, &[], |draw| draws.push(draw));
        assert_eq!(
            draws.first().unwrap().texture,
            Texture::Creature { pose: 0, frame: 1 }
        );
        assert_eq!(draws.last().unwrap().texture, Texture::AlgaeClump);
        scene.reduced_motion = true;
        draws.clear();
        plan(&view, &scene, &rays, &[], |draw| draws.push(draw));
        assert_eq!(
            draws.first().unwrap().texture,
            Texture::Creature { pose: 0, frame: 0 }
        );
    }

    #[test]
    fn inactive_creature_or_fully_occluding_wall_emit_no_strips() {
        let (view, mut scene) = fixture();
        let rays = [Ray {
            wall_depth: 1.,
            fragments: &[],
        }; 60];
        plan(&view, &scene, &rays, &[], |_| panic!("strip behind wall"));
        scene.creature = None;
        let rays = [Ray {
            wall_depth: 99.,
            fragments: &[],
        }; 60];
        plan(&view, &scene, &rays, &[], |_| {
            panic!("strip while inactive")
        });
    }
}
