include!("llbc_fresh_host_record_fixture.rs");

struct Model {
    stamp: u32,
}

pub struct Frame {
    model: Model,
    editing: Option<u32>,
}

fn build_snapshot(model: &Model) -> Snapshot {
    Snapshot {
        version: 1,
        next_id: model.stamp,
        tasks: Vec::new(),
    }
}

fn render(model: &Model, editing: &Option<u32>) {
    std::hint::black_box((model.stamp, editing));
}

pub fn apply(frame: &Frame, save: bool) {
    if save {
        persist("fixture-apply", &build_snapshot(&frame.model));
    }
    render(&frame.model, &frame.editing);
}
