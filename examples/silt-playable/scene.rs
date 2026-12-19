use crate::imports::*;
// These are separate ordered passes. Render floor, walls, cabinets and sprites
// between them; draw the water wash and UI afterwards.
fn ceiling(w: f64, h: f64) {
    let ctx = context();
    let horizon = h * 0.47;
    let sky = linear(ctx, 0.0, 0.0, 0.0, horizon);
    stop(sky, 0.0, "#191b26");
    stop(sky, 0.74, "#34313d");
    stop(sky, 1.0, "#4a3d49");
    gradient(ctx, sky);
    release(sky);
    fill(ctx, 0.0, 0.0, w, horizon);
    color(ctx, "#110e1a70");
    let mut y = 3.0;
    while y < horizon * 0.8 {
        let height = (horizon - y) * 0.025;
        fill(ctx, 0.0, y, w, if height < 1.0 { 1.0 } else { height });
        y += (y + 8.0) * 0.42;
    }
    release(ctx);
}

fn vignette(w: f64, h: f64) {
    let ctx = context();
    let fade = radial(
        ctx,
        w * 0.53,
        h * 0.45,
        h * 0.07,
        w * 0.5,
        h * 0.52,
        w * 0.63,
    );
    stop(fade, 0.0, "rgba(13,4,24,0)");
    stop(fade, 0.72, "rgba(19,8,26,.23)");
    stop(fade, 1.0, "rgba(12,4,24,.88)");
    gradient(ctx, fade);
    release(fade);
    fill(ctx, 0.0, 0.0, w, h);
    release(ctx);
}

/// JS-first adapted renderer. It uses the same map as gameplay rather than
/// copying the tiles into a host-owned array.
pub fn draw(w: f64, h: f64, px: f64, py: f64, heading: f64, flood: f64, relays: u32) {
    ceiling(w, h);
    let ctx = context();
    let horizon = h * 0.47;
    color(ctx, if flood > 0.10 { "#355562" } else { "#3c313a" });
    fill(ctx, 0.0, horizon, w, h - horizon);
    let columns = 160.0;
    let col = w / columns;
    let mut ix = 0.0;
    while ix < columns {
        let shift = (ix - 80.0) * 0.00725;
        let a = heading + shift;
        let dx = crate::cosine(a);
        let dy = crate::sine(a);
        let mut d = 0.05;
        let mut near = 0.0;
        let mut kind = 0;
        while d < 26.0 {
            let x = px + dx * d;
            let y = py + dy * d;
            if x < 0.0 || y < 0.0 || x >= 17.0 || y >= 15.0 {
                break;
            }
            let cell_x = x as i32;
            let cell_y = y as i32;
            let tile = crate::tile(cell_x, cell_y);
            if tile == 35 {
                break;
            }
            let ox = x - cell_x as f64;
            let oy = y - cell_y as f64;
            if kind == 0 && ox > 0.29 && ox < 0.71 && oy > 0.29 && oy < 0.71 {
                if tile == 97 {
                    kind = 2;
                }
                if tile == 98 {
                    kind = 3;
                }
                if tile == 99 {
                    kind = 4;
                }
                if tile == 69 {
                    kind = 5;
                }
                if kind != 0 {
                    near = d;
                }
            }
            d += 0.055;
        }
        let z = d * crate::cosine(shift);
        let high = h * 0.95 / z;
        let x = col * ix;
        let top = horizon - high * 0.53;
        {
            let tone = if z < 1.4 {
                "#775c73"
            } else if z < 3.8 {
                "#604c62"
            } else if z < 7.7 {
                "#483c53"
            } else {
                "#30283d"
            };
            color(ctx, tone);
            fill(ctx, x, top, col + 1.0, high);
            color(ctx, "#211c3288");
            fill(ctx, x, top + high * 0.15, col + 1.0, high * 0.045);
            fill(ctx, x, top + high * 0.79, col + 1.0, high * 0.085);
            if flood > 0.10 {
                color(ctx, "#336d7cb0");
                fill(
                    ctx,
                    x,
                    top + high * (1.0 - flood * 0.24),
                    col + 1.0,
                    high * flood * 0.24,
                );
            }
        }
        if kind > 1 {
            let high = h * 0.70 / (near * crate::cosine(shift));
            let top = horizon - high * 0.50;
            let active = (kind == 2 && relays & 1 != 0)
                || (kind == 3 && relays & 2 != 0)
                || (kind == 4 && relays & 4 != 0)
                || (kind == 5 && relays == 7);
            let face = if active {
                "#698c79"
            } else if kind == 5 {
                "#a77760"
            } else {
                "#9a705a"
            };
            color(ctx, "#453b50");
            fill(ctx, x, top + high * 0.22, col + 1.0, high * 0.78);
            color(ctx, face);
            fill(ctx, x, top + high * 0.24, col + 1.0, high * 0.18);
            color(ctx, "#302b42");
            fill(ctx, x, top + high * 0.48, col + 1.0, high * 0.29);
        }
        ix += 1.0;
    }
    release(ctx);
    vignette(w, h);
}
