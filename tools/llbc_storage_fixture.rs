pub struct Flat { pub first:u32, pub second:u32, pub enabled:bool }
pub struct Observation { pub before:u32, pub after:u32, pub enabled:bool }
fn observe(value:&Flat)->u32 { value.first }
fn increment(value:&mut Flat) { value.first += 1; }
impl Flat {
    fn read(&self)->u32 { self.first }
    fn add(&mut self, amount:u32) { self.first += amount; }
}
pub fn shared_then_mutate(first:u32, enabled:bool)->Observation {
    let mut value=Flat {first, second:19, enabled};
    let before=observe(&value);
    increment(&mut value);
    Observation {before, after:value.first, enabled:value.enabled}
}
pub fn methods(first:u32, amount:u32, enabled:bool)->Observation {
    let mut value=Flat {first, second:19, enabled};
    let before=value.read();
    value.add(amount);
    Observation {before, after:value.first, enabled:value.enabled}
}
fn write_before(value:&mut Flat, amount:u32) { value.first=7; value.second += amount; }
fn write_after(value:&mut Flat, amount:u32) { value.second += amount; value.first=7; }
pub fn ordered_before(first:u32, second:u32, amount:u32)->u32 {
    let mut value=Flat {first, second, enabled:false};
    write_before(&mut value,amount);
    value.first
}
pub fn ordered_after(first:u32, second:u32, amount:u32)->u32 {
    let mut value=Flat {first, second, enabled:false};
    write_after(&mut value,amount);
    value.first
}
pub fn repeated(first:u32, enabled:bool)->Observation {
    let mut value=Flat {first, second:19, enabled};
    increment(&mut value);
    let before=observe(&value);
    increment(&mut value);
    Observation {before, after:value.first, enabled:value.enabled}
}
