pub mod arithmetic {
    pub fn bump(x: u32) -> u32 {
        x + 1
    }
}

mod operations {
    pub fn twice(x: u32) -> u32 {
        x + x
    }
}

pub use operations::twice;
