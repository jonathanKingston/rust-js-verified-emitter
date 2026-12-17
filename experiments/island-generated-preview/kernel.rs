struct Cell {
    cost: u32,
    previous: u32,
    explored: u32,
}

fn collect(cells: &Vec<Cell>, end: u32, start: u32, found: bool) -> Vec<u32> {
    let mut count = 0u32;
    if found {
        let mut node = end;
        loop {
            count += 1;
            if node == start { break; }
            node = cells[node as usize].previous;
        }
    }
    let mut result = Vec::new();
    result.push(count);
    let mut i = 0u32;
    while i < 640 {
        result.push(cells[i as usize].explored);
        i += 1;
    }
    if found {
        let mut node = end;
        loop {
            result.push(node);
            if node == start { break; }
            node = cells[node as usize].previous;
        }
    }
    result
}

/// Return [route length, 640 explored bits, then end-to-start node IDs].
/// The caller supplies 640 terrain weights in row-major order.
pub fn solve_owned(terrain: &Vec<u32>, start: u32, end: u32, weighted: u32) -> Vec<u32> {
    let mut cells = Vec::new();
    let mut i = 0u32;
    while i < 640 {
        cells.push(Cell { cost: 4294967295u32, previous: 0, explored: 0 });
        i += 1;
    }
    if terrain.len() != 640 || start >= 640 || end >= 640 || terrain[start as usize] == 0 || terrain[end as usize] == 0 {
        return collect(&cells, end, start, false);
    }
    cells[start as usize].cost = 0;
    loop {
        let mut node = 640u32;
        let mut cost = 4294967295u32;
        i = 0;
        while i < 640 {
            if cells[i as usize].explored == 0 && cells[i as usize].cost < cost {
                node = i;
                cost = cells[i as usize].cost;
            }
            i += 1;
        }
        if node == 640 {
            return collect(&cells, end, start, false);
        }
        cells[node as usize].explored = 1;
        if node == end {
            return collect(&cells, end, start, true);
        }
        let x = node % 32;
        let y = node / 32;
        let mut d = 0u32;
        while d < 4 {
            let mut next = 640;
            if d == 0 && x > 0 { next = node - 1; }
            if d == 1 && x < 31 { next = node + 1; }
            if d == 2 && y > 0 { next = node - 32; }
            if d == 3 && y < 19 { next = node + 32; }
            if next != 640 && terrain[next as usize] != 0 {
                let mut weight = 1;
                if weighted != 0 { weight = terrain[next as usize]; }
                let via = cost + weight;
                if via < cells[next as usize].cost {
                    cells[next as usize].cost = via;
                    cells[next as usize].previous = node;
                }
            }
            d += 1;
        }
    }
}
