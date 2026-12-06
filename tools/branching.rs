pub fn equal_u32(left: u32, right: u32) -> bool {
    left == right
}

pub fn different_u32(left: u32, right: u32) -> bool {
    left != right
}

pub fn equal_bool(left: bool, right: bool) -> bool {
    left == right
}

pub fn different_bool(left: bool, right: bool) -> bool {
    left != right
}

fn rhs(value: bool, trap: bool) -> bool {
    if trap {
        panic!("right operand");
    }
    value
}

pub fn both(left: bool, right: bool, trap: bool) -> bool {
    left && rhs(right, trap)
}

pub fn either(left: bool, right: bool, trap: bool) -> bool {
    left || rhs(right, trap)
}

struct Visits {
    count: u32,
}

impl Visits {
    fn subject(&mut self, mode: u32, trap: bool) -> u32 {
        if trap {
            panic!("match subject");
        }
        self.count = self.count + 1;
        mode
    }
}

pub fn classify(mode: u32, trap: bool) -> u32 {
    let mut visits = Visits { count: 0 };
    let arm = match visits.subject(mode, trap) {
        0 | 7 => 10,
        1 => 20,
        2 => return 50,
        3 => panic!("match arm"),
        u32::MAX => 30,
        _ => 40,
    };
    arm + visits.count
}
