// Refused until dyn Trait dispatch lands.
pub trait Shape {
    fn area(&self) -> u32;
}

pub struct Square {
    pub side: u32,
}

impl Shape for Square {
    fn area(&self) -> u32 {
        self.side
    }
}

fn measure(shape: &dyn Shape) -> u32 {
    shape.area()
}

pub fn square_area(side: u32) -> u32 {
    measure(&Square { side })
}
