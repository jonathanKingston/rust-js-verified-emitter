// Local enums with payloads, matched with nested patterns.

pub enum Shape {
    Circle(u32),
    Rect { w: u32, h: u32 },
    Empty,
}

pub enum Light {
    Red,
    Amber,
    Green,
}

pub enum Event {
    Draw(Shape, bool),
    Signal { light: Light, after: u32 },
    Quit,
}

pub struct Tagged {
    pub id: u32,
    pub shape: Shape,
}

pub fn shape(kind: u32, a: u32, b: u32) -> Shape {
    if kind == 0 {
        Shape::Circle(a)
    } else if kind == 1 {
        Shape::Rect { w: a, h: b }
    } else {
        Shape::Empty
    }
}

fn light(code: u32) -> Light {
    match code {
        0 => Light::Red,
        1 => Light::Amber,
        _ => Light::Green,
    }
}

pub fn event(kind: u32, a: u32, b: u32, flag: bool) -> Event {
    match kind {
        0 => Event::Draw(shape(a, b, a), flag),
        1 => Event::Signal {
            light: light(a),
            after: b,
        },
        _ => Event::Quit,
    }
}

fn size(s: &Shape) -> u32 {
    match s {
        Shape::Circle(r) => *r + *r,
        Shape::Rect { w, h } => *w + *h,
        Shape::Empty => 0,
    }
}

pub fn perimeter(s: Shape) -> u32 {
    size(&s)
}

pub fn pair(x: Shape, y: Shape) -> u32 {
    match (x, y) {
        (Shape::Rect { w: 0, h }, _) => h,
        (Shape::Circle(r), Shape::Circle(s)) => r + s,
        (_, Shape::Empty) => 1,
        _ => 2,
    }
}

pub fn score(e: Event) -> u32 {
    match e {
        Event::Draw(Shape::Circle(r), true) => r,
        Event::Draw(Shape::Rect { w, h: 7 }, _) => w + 7,
        Event::Draw(s, false) => size(&s) + 1,
        Event::Draw(_, true) => 3,
        Event::Signal {
            light: Light::Red, ..
        } => 0,
        Event::Signal {
            light: Light::Amber,
            after,
        } => after - 1,
        Event::Signal { after: 0, .. } => 4,
        Event::Signal { after, .. } => after,
        Event::Quit => 5,
    }
}

pub fn tag(id: u32, kind: u32, a: u32) -> Tagged {
    Tagged {
        id,
        shape: shape(kind, a, id),
    }
}

pub fn tagged_size(id: u32, kind: u32, a: u32) -> u32 {
    let t = tag(id, kind, a);
    match t.shape {
        Shape::Empty => t.id,
        s => size(&s),
    }
}

pub fn reshape(s: Shape) -> Shape {
    match s {
        Shape::Circle(r) => Shape::Rect { w: r, h: r },
        Shape::Rect { w, h } => Shape::Circle(w + h),
        Shape::Empty => Shape::Empty,
    }
}
