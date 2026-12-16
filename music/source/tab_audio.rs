// App policy is Rust; platform operations are generated from the binding manifest.
unsafe extern "Rust" {
    safe fn load(slot: u32) -> u32;
    safe fn store(slot: u32, value: u32);
    safe fn release(handle: u32);
    safe fn find(selector: &str) -> u32;
    safe fn text(node: u32, value: &str);
    safe fn disabled(node: u32, value: bool);
    safe fn hidden(node: u32, value: bool);
    safe fn click(node: u32) -> u32;
    safe fn pagehide() -> u32;
    safe fn create_stage(canvas: u32) -> u32;
    safe fn stage_update(stage: u32, analyser: u32, live: bool);
    safe fn request_frame(session: u32);
    safe fn supports_picker() -> bool;
    safe fn supports_audio() -> bool;
    safe fn choose(session: u32);
    safe fn video_tracks(stream: u32) -> u32;
    safe fn audio_tracks(stream: u32) -> u32;
    safe fn all_tracks(stream: u32) -> u32;
    safe fn length(list: u32) -> u32;
    safe fn item(list: u32, index: u32) -> u32;
    safe fn settings(track: u32) -> u32;
    safe fn is_tab(settings: u32) -> bool;
    safe fn is_live(track: u32) -> bool;
    safe fn stop_track(track: u32);
    safe fn new_context() -> u32;
    safe fn new_source(context: u32, stream: u32) -> u32;
    safe fn new_analyser(context: u32) -> u32;
    safe fn analyser_fft(analyser: u32, size: u32);
    safe fn analyser_smoothing(analyser: u32, value: f64);
    safe fn connect(source: u32, analyser: u32) -> u32;
    safe fn disconnected(node: u32);
    safe fn close_context(context: u32);
    safe fn listen_ended(track: u32, session: u32) -> u32;
    safe fn remove_listener(listener: u32);
    safe fn resume(context: u32, session: u32);
    safe fn error_named(error: u32, name: &str) -> bool;
}

// Local scalar slots: session state, DOM handles, and one audio graph.
const STATE: u32 = 0;
const BUTTON: u32 = 1;
const STATUS: u32 = 2;
const PANEL: u32 = 3;
const STAGE: u32 = 4;
const STREAM: u32 = 5;
const TRACK: u32 = 6;
const CONTEXT: u32 = 7;
const SOURCE: u32 = 8;
const ANALYSER: u32 = 9;
const LISTENER: u32 = 10;

fn phase(state: u32) -> u32 {
    state & 3
}
fn token(state: u32) -> u32 {
    state & 0xffff_fffc
}

fn view(label: &str, detail: &str, locked: bool) {
    text(load(BUTTON), label);
    text(load(STATUS), detail);
    disabled(load(BUTTON), locked);
}

fn stop_tracks(list: u32) {
    let mut index = 0;
    let count = length(list);
    while index != count {
        let track = item(list, index);
        stop_track(track);
        release(track);
        index = index.wrapping_add(1);
    }
    release(list);
}

fn dispose(stream: u32) {
    stop_tracks(all_tracks(stream));
    release(stream);
}

fn clear(slot: u32) {
    release(load(slot));
    store(slot, 0);
}

fn stop(state: u32, detail: &str) {
    store(STATE, token(state).wrapping_add(4));
    remove_listener(load(LISTENER));
    store(LISTENER, 0);
    dispose(load(STREAM));
    store(STREAM, 0);
    clear(TRACK);
    disconnected(load(SOURCE));
    disconnected(load(ANALYSER));
    stage_update(load(STAGE), 0, false);
    hidden(load(PANEL), true);
    clear(SOURCE);
    clear(ANALYSER);
    close_context(load(CONTEXT));
    clear(CONTEXT);
    view("Share tab audio", detail, false);
}

pub fn mount() {
    store(BUTTON, find("#share-tab"));
    store(STATUS, find("#tab-audio-status"));
    store(PANEL, find("#tab-spectrum-panel"));
    if supports_picker() && supports_audio() {
        let canvas = find("#tab-spectrum");
        store(STAGE, create_stage(canvas));
        release(canvas);
        release(click(load(BUTTON)));
        release(pagehide());
        view(
            "Share tab audio",
            "See a live spectrum without recording the tab.",
            false,
        );
    } else {
        view(
            "Share tab audio",
            "Tab audio needs a supported desktop browser. You can still add audio files.",
            true,
        );
    }
}

pub fn toggle() {
    let state = load(STATE);
    if phase(state) == 0 {
        store(STATE, state | 1);
        view(
            "Share tab audio",
            "Choose a browser tab and turn on tab audio.",
            true,
        );
        choose(token(state));
    } else if phase(state) & 2 != 0 {
        stop(state, "Tab sharing stopped.");
    }
}

pub fn cancel() {
    let state = load(STATE);
    if phase(state) != 0 {
        stop(state, "Tab sharing stopped.");
    }
}

pub fn picked(session: u32, stream: u32) {
    let state = load(STATE);
    if phase(state) != 1 || token(state) != session {
        dispose(stream);
        return;
    }
    store(STREAM, stream);
    let video = video_tracks(stream);
    let mut tab = false;
    if length(video) == 1 {
        let track = item(video, 0);
        let current = settings(track);
        tab = is_tab(current);
        release(current);
        release(track);
    }
    // Browser picker requires video, but nothing in this app reads video frames.
    stop_tracks(video);
    if !tab {
        stop(state, "Choose a browser tab, not a window or screen.");
        return;
    }
    let audio = audio_tracks(stream);
    let mut track = 0;
    if length(audio) == 1 {
        track = item(audio, 0);
    }
    release(audio);
    store(TRACK, track);
    if !is_live(track) {
        stop(
            state,
            "No tab audio was shared. Use a browser that supports tab audio and turn it on in the sharing picker.",
        );
        return;
    }

    store(STATE, session | 2);
    view("Stop sharing", "Starting tab audio…", false);
    let context = new_context();
    store(CONTEXT, context);
    let source = new_source(context, stream);
    store(SOURCE, source);
    let analyser = new_analyser(context);
    store(ANALYSER, analyser);
    if source == 0 || analyser == 0 {
        stop(
            state,
            "Could not start tab audio. Try sharing a tab with audio.",
        );
        return;
    }
    analyser_fft(analyser, 1024);
    analyser_smoothing(analyser, 0.62);
    let connected = connect(source, analyser);
    if connected == 0 {
        stop(
            state,
            "Could not start tab audio. Try sharing a tab with audio.",
        );
        return;
    }
    release(connected);
    store(LISTENER, listen_ended(track, session));
    resume(context, session);
}

pub fn resumed(session: u32) {
    let state = load(STATE);
    if phase(state) != 2 || token(state) != session {
        return;
    }
    if is_live(load(TRACK)) {
        store(STATE, session | 3);
        hidden(load(PANEL), false);
        view(
            "Stop sharing",
            "Live tab audio. Nothing is recorded or added to the mix.",
            false,
        );
        frame(session);
    } else {
        stop(state, "Tab sharing stopped.");
    }
}

pub fn frame(session: u32) {
    let state = load(STATE);
    if phase(state) == 3 && token(state) == session {
        stage_update(load(STAGE), load(ANALYSER), true);
        request_frame(session);
    }
}

pub fn ended(session: u32) {
    let state = load(STATE);
    if phase(state) & 2 != 0 && token(state) == session {
        stop(state, "Tab sharing stopped.");
    }
}

pub fn failed(session: u32, error: u32) {
    let state = load(STATE);
    let dismissed = phase(state) == 1
        && (error_named(error, "NotAllowedError") || error_named(error, "AbortError"));
    release(error);
    if phase(state) == 0 || token(state) != session {
        return;
    }
    if dismissed {
        stop(state, "No tab shared.");
    } else {
        stop(
            state,
            "Could not start tab audio. Try sharing a tab with audio.",
        );
    }
}
