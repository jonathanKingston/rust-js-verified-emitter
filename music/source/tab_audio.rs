// Browser objects are opaque to this controller. The bridge retains one
// capture graph and relays native picker, resume and track-ended callbacks.
unsafe extern "Rust" {
    safe fn load_state() -> u32;
    safe fn store_state(state: u32);
    safe fn can_share() -> bool;
    safe fn choose_tab(session: u32);
    safe fn discard_capture(session: u32);
    safe fn start_analyser(session: u32);
    safe fn set_view(label: &str, detail: &str, disabled: bool, live: bool);
}

// Two low bits encode the phase; the high bits identify the active session.
fn phase(state: u32) -> u32 {
    state & 3
}
fn token(state: u32) -> u32 {
    state & 0xffff_fffc
}
fn retire(state: u32) -> u32 {
    token(state).wrapping_add(4)
}

fn stop(state: u32, detail: &str) {
    store_state(retire(state));
    discard_capture(token(state));
    set_view("Share tab audio", detail, false, false);
}

pub fn mount() {
    if can_share() {
        set_view(
            "Share tab audio",
            "See a live spectrum without recording the tab.",
            false,
            false,
        );
    } else {
        set_view(
            "Share tab audio",
            "Tab audio needs a supported desktop browser. You can still add audio files.",
            true,
            false,
        );
    }
}

pub fn toggle() {
    if !can_share() {
        return;
    }
    let state = load_state();
    if phase(state) == 0 {
        store_state(state | 1);
        set_view(
            "Share tab audio",
            "Choose a browser tab and turn on tab audio.",
            true,
            false,
        );
        choose_tab(token(state));
    } else if phase(state) >= 2 {
        stop(state, "Tab sharing stopped.");
    }
}

pub fn cancel() {
    let state = load_state();
    if phase(state) != 0 {
        stop(state, "Tab sharing stopped.");
    }
}

pub fn picked(session: u32, is_browser_tab: bool, has_live_audio: bool) {
    let state = load_state();
    if phase(state) != 1 || token(state) != session {
        discard_capture(session);
        return;
    }
    if !is_browser_tab {
        stop(state, "Choose a browser tab, not a window or screen.");
        return;
    }
    if !has_live_audio {
        stop(
            state,
            "No tab audio was shared. Use a browser that supports tab audio and turn it on in the sharing picker.",
        );
        return;
    }
    store_state(session | 2);
    set_view("Stop sharing", "Starting tab audio…", false, false);
    start_analyser(session);
}

pub fn resumed(session: u32, has_live_audio: bool) {
    let state = load_state();
    if phase(state) != 2 || token(state) != session {
        return;
    }
    if has_live_audio {
        store_state(session | 3);
        set_view(
            "Stop sharing",
            "Live tab audio. Nothing is recorded or added to the mix.",
            false,
            true,
        );
    } else {
        stop(state, "Tab sharing stopped.");
    }
}

pub fn ended(session: u32) {
    let state = load_state();
    if phase(state) >= 2 && token(state) == session {
        stop(state, "Tab sharing stopped.");
    }
}

pub fn failed(session: u32, dismissed: bool) {
    let state = load_state();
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
