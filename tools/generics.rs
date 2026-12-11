// Generic functions and traits with static dispatch. Each public function is
// monomorphic; the emitter instantiates the generic code it reaches.

pub struct Square {
    pub side: u32,
}

pub struct Rect {
    pub width: u32,
    pub height: u32,
}

pub trait Shape {
    fn area(&self) -> u32;

    // A default method calls a required one through `Self`.
    fn doubled(&self) -> u32 {
        self.area() + self.area()
    }

    // An associated function without a receiver.
    fn sides() -> u32;
}

// A supertrait: the default method reaches `Shape` through the parent clause.
pub trait Labelled: Shape {
    fn label(&self) -> u32;

    fn score(&self) -> u32 {
        self.label() + self.doubled()
    }
}

// A method with its own type parameter, in a separate trait: Aeneas cannot
// extract a trait whose method is bounded by the trait itself.
pub trait Pairing: Shape {
    fn plus<O: Shape>(&self, other: &O) -> u32 {
        self.area() + other.area()
    }
}

impl Pairing for Square {}

impl Pairing for Rect {}

impl Shape for Square {
    fn area(&self) -> u32 {
        self.side + self.side
    }

    fn sides() -> u32 {
        4
    }
}

impl Shape for Rect {
    fn area(&self) -> u32 {
        self.width + self.height
    }

    // Overrides the default.
    fn doubled(&self) -> u32 {
        self.area() + 1
    }

    fn sides() -> u32 {
        4
    }
}

impl Labelled for Square {
    fn label(&self) -> u32 {
        1
    }
}

impl Labelled for Rect {
    fn label(&self) -> u32 {
        2
    }
}

fn pick<T: Copy>(first: bool, left: T, right: T) -> T {
    if first { left } else { right }
}

fn total<S: Shape>(shape: &S) -> u32 {
    shape.doubled()
}

// Passes its own clause on to another generic function.
fn forward<S: Shape>(shape: &S) -> u32 {
    total(shape)
}

fn ranked<L: Labelled>(item: &L) -> u32 {
    item.score()
}

fn corners<S: Shape>() -> u32 {
    S::sides()
}

// Generic recursion with one instance per type.
fn repeat<S: Shape>(shape: &S, times: u32) -> u32 {
    if times == 0 {
        0
    } else {
        shape.area() + repeat(shape, times - 1)
    }
}

pub fn pick_u32(first: bool, left: u32, right: u32) -> u32 {
    pick(first, left, right)
}

pub fn pick_bool(first: bool, left: bool, right: bool) -> bool {
    pick(first, left, right)
}

pub fn pick_i32(first: bool, left: i32, right: i32) -> i32 {
    pick(first, left, right)
}

pub fn square_total(side: u32) -> u32 {
    total(&Square { side })
}

pub fn rect_total(width: u32, height: u32) -> u32 {
    forward(&Rect { width, height })
}

pub fn mixed(side: u32, width: u32, height: u32) -> u32 {
    let square = Square { side };
    let rect = Rect { width, height };
    square.plus(&rect) + rect.plus(&square)
}

pub fn scores(side: u32, width: u32) -> u32 {
    ranked(&Square { side }) + ranked(&Rect { width, height: 0 })
}

pub fn sides_total() -> u32 {
    corners::<Square>() + corners::<Rect>()
}

pub fn repeated(side: u32, times: u32) -> u32 {
    repeat(&Square { side }, times) + repeat(&Rect { width: side, height: 1 }, times)
}

pub fn chosen_total(first: bool, side: u32, width: u32) -> u32 {
    pick(first, total(&Square { side }), total(&Rect { width, height: width }))
}

// Generic structs become one record shape per argument list.
pub struct Pair<T> {
    pub left: T,
    pub right: T,
}

fn swap<T: Copy>(pair: &Pair<T>) -> Pair<T> {
    Pair {
        left: pair.right,
        right: pair.left,
    }
}

// A local trait implemented for primitive types.
pub trait Size {
    fn size(self) -> u32;
}

impl Size for u32 {
    fn size(self) -> u32 {
        self
    }
}

impl Size for bool {
    fn size(self) -> u32 {
        if self { 1 } else { 0 }
    }
}

pub struct Tile<T> {
    pub value: T,
}

// A generic impl: the clause on `T` is resolved per instance.
impl<T: Size + Copy> Shape for Tile<T> {
    fn area(&self) -> u32 {
        self.value.size() + 1
    }

    fn sides() -> u32 {
        4
    }
}

pub fn swapped_left(left: u32, right: u32) -> u32 {
    swap(&Pair { left, right }).left
}

pub fn swapped_flag(left: bool, right: bool) -> bool {
    swap(&Pair { left, right }).right
}

pub fn make_pair(left: i32, right: i32) -> Pair<i32> {
    swap(&Pair { left: right, right: left })
}

pub fn tiles(value: u32, flag: bool) -> u32 {
    total(&Tile { value }) + total(&Tile { value: flag }) + Tile::<bool>::sides()
}
