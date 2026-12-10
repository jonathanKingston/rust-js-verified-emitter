pub struct Empty {}
pub struct OtherEmpty {}
pub type UnitAlias = ();
pub type EmptyAlias = Empty;
pub struct Wrapped {
    pub empty: Empty,
    pub other: OtherEmpty,
    pub value: u32,
}
pub fn empty() -> Empty {
    Empty {}
}
pub fn other() -> OtherEmpty {
    OtherEmpty {}
}
pub fn unit() -> () {
    ()
}
pub fn unit_alias() -> UnitAlias {
    ()
}
pub fn empty_alias() -> EmptyAlias {
    Empty {}
}
fn relay(value: Empty) -> Empty {
    value
}
pub fn choose(flag: bool, count: u32) -> Wrapped {
    let value = if flag { relay(empty()) } else { Empty {} };
    let wrapped = Wrapped {
        empty: value,
        other: other(),
        value: count,
    };
    if flag {
        advance(wrapped)
    } else {
        preserve(wrapped)
    }
}
fn advance(mut value: Wrapped) -> Wrapped {
    value.value += 1;
    value
}
fn preserve(value: Wrapped) -> Wrapped {
    value
}
pub fn sequence(count: u32) -> Empty {
    let _checked = count + 1;
    Empty {}
}
