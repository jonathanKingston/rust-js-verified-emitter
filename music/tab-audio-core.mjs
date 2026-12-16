// Generated from Charon LLBC.
import { store_state as $host33 } from "./tab-audio-browser.mjs";

import { discard_capture as $host36 } from "./tab-audio-browser.mjs";

import { set_view as $host38 } from "./tab-audio-browser.mjs";

import { can_share as $host34 } from "./tab-audio-browser.mjs";

import { load_state as $host32 } from "./tab-audio-browser.mjs";

import { choose_tab as $host35 } from "./tab-audio-browser.mjs";

import { start_analyser as $host37 } from "./tab-audio-browser.mjs";

function $bool(value) {
  if (typeof value !== "boolean") throw new TypeError("Expected a Rust bool");
}

function $u32(value) {
  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {
    throw new RangeError("Expected a Rust u32");
  }
}

function $f20(v1) {
  let v0, v2;
  v2 = v1;
  v0 = ((v2 & 3) >>> 0);
  return v0;
}

function $f21(v1) {
  let v0, v2;
  v2 = v1;
  v0 = ((v2 & 4294967292) >>> 0);
  return v0;
}

function $f22(v1) {
  let v0, v2, v3;
  v3 = v1;
  v2 = $f21(v3);
  v0 = (v2 + 4 >>> 0);
  return v0;
}

function $f23(v1, v2) {
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12;
  v5 = v1;
  v4 = $f22(v5);
  v3 = $host33(v4);
  v8 = v1;
  v7 = $f21(v8);
  v6 = $host36(v7);
  v11 = "Share tab audio";
  v10 = v11;
  v12 = v2;
  v9 = $host38(v10, v12, false, false);
  v0 = undefined;
  return v0;
}

function $f24() {
  let v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11;
  v1 = $host34();
  if (v1) {
  } else {
    v9 = "Share tab audio";
    v8 = v9;
    v11 = "Tab audio needs a supported desktop browser. You can still add audio files.";
    v10 = v11;
    v7 = $host38(v8, v10, true, false);
    v0 = undefined;
    return v0;
  }
  v4 = "Share tab audio";
  v3 = v4;
  v6 = "See a live spectrum without recording the tab.";
  v5 = v6;
  v2 = $host38(v3, v5, false, false);
  v0 = undefined;
  return v0;
}

function $f25() {
  let v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23;
  v1 = $host34();
  if (v1) {
  } else {
    v0 = undefined;
    return v0;
  }
  v2 = $host32();
  v5 = v2;
  v4 = $f20(v5);
  v3 = v4 === 0;
  if (v3) {
    v8 = v2;
    v7 = ((v8 | 1) >>> 0);
    v6 = $host33(v7);
    v11 = "Share tab audio";
    v10 = v11;
    v13 = "Choose a browser tab and turn on tab audio.";
    v12 = v13;
    v9 = $host38(v10, v12, true, false);
    v16 = v2;
    v15 = $f21(v16);
    v14 = $host35(v15);
    v0 = undefined;
  } else {
    v19 = v2;
    v18 = $f20(v19);
    v17 = (v18 >= 2);
    if (v17) {
      v21 = v2;
      v23 = "Tab sharing stopped.";
      v22 = v23;
      v20 = $f23(v21, v22);
      v0 = undefined;
    } else {
      v0 = undefined;
    }
  }
  return v0;
}

function $f26() {
  let v0, v1, v2, v3, v4, v5, v6, v7, v8;
  v1 = $host32();
  v4 = v1;
  v3 = $f20(v4);
  v2 = v3 !== 0;
  if (v2) {
  } else {
    v0 = undefined;
    return v0;
  }
  v6 = v1;
  v8 = "Tab sharing stopped.";
  v7 = v8;
  v5 = $f23(v6, v7);
  v0 = undefined;
  return v0;
}

function $f27(v1, v2, v3) {
  $u32(v1);
  $bool(v2);
  $bool(v3);
  let v0, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33;
  v4 = $host32();
  v7 = v4;
  v6 = $f20(v7);
  v5 = v6 !== 1;
  if (v5) {
    v13 = v1;
    v12 = $host36(v13);
    v0 = undefined;
  } else {
    v10 = v4;
    v9 = $f21(v10);
    v11 = v1;
    v8 = v9 !== v11;
    if (v8) {
      v13 = v1;
      v12 = $host36(v13);
      v0 = undefined;
    } else {
      v14 = v2;
      if (v14) {
        v19 = v3;
        if (v19) {
          v26 = v1;
          v25 = ((v26 | 2) >>> 0);
          v24 = $host33(v25);
          v29 = "Stop sharing";
          v28 = v29;
          v31 = "Starting tab audio…";
          v30 = v31;
          v27 = $host38(v28, v30, false, false);
          v33 = v1;
          v32 = $host37(v33);
          v0 = undefined;
          return v0;
        } else {
          v21 = v4;
          v23 = "No tab audio was shared. Use a browser that supports tab audio and turn it on in the sharing picker.";
          v22 = v23;
          v20 = $f23(v21, v22);
          v0 = undefined;
        }
      } else {
        v16 = v4;
        v18 = "Choose a browser tab, not a window or screen.";
        v17 = v18;
        v15 = $f23(v16, v17);
        v0 = undefined;
      }
    }
  }
  return v0;
}

function $f28(v1, v2) {
  $u32(v1);
  $bool(v2);
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23;
  v3 = $host32();
  v6 = v3;
  v5 = $f20(v6);
  v4 = v5 !== 2;
  if (v4) {
  } else {
    v9 = v3;
    v8 = $f21(v9);
    v10 = v1;
    v7 = v8 !== v10;
    if (v7) {
    } else {
      v11 = v2;
      if (v11) {
        v14 = v1;
        v13 = ((v14 | 3) >>> 0);
        v12 = $host33(v13);
        v17 = "Stop sharing";
        v16 = v17;
        v19 = "Live tab audio. Nothing is recorded or added to the mix.";
        v18 = v19;
        v15 = $host38(v16, v18, false, true);
        v0 = undefined;
      } else {
        v21 = v3;
        v23 = "Tab sharing stopped.";
        v22 = v23;
        v20 = $f23(v21, v22);
        v0 = undefined;
      }
      return v0;
    }
  }
  v0 = undefined;
  return v0;
}

function $f29(v1) {
  $u32(v1);
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13;
  v2 = $host32();
  v5 = v2;
  v4 = $f20(v5);
  v3 = (v4 >= 2);
  if (v3) {
    v8 = v2;
    v7 = $f21(v8);
    v9 = v1;
    v6 = v7 === v9;
    if (v6) {
      v11 = v2;
      v13 = "Tab sharing stopped.";
      v12 = v13;
      v10 = $f23(v11, v12);
      v0 = undefined;
      return v0;
    } else {
    }
  } else {
  }
  v0 = undefined;
  return v0;
}

function $f30(v1, v2) {
  $u32(v1);
  $bool(v2);
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19;
  v3 = $host32();
  v6 = v3;
  v5 = $f20(v6);
  v4 = v5 === 0;
  if (v4) {
  } else {
    v9 = v3;
    v8 = $f21(v9);
    v10 = v1;
    v7 = v8 !== v10;
    if (v7) {
    } else {
      v11 = v2;
      if (v11) {
        v13 = v3;
        v15 = "No tab shared.";
        v14 = v15;
        v12 = $f23(v13, v14);
        v0 = undefined;
      } else {
        v17 = v3;
        v19 = "Could not start tab audio. Try sharing a tab with audio.";
        v18 = v19;
        v16 = $f23(v17, v18);
        v0 = undefined;
      }
      return v0;
    }
  }
  v0 = undefined;
  return v0;
}

export { $f24 as mount, $f25 as toggle, $f26 as cancel, $f27 as picked, $f28 as resumed, $f29 as ended, $f30 as failed };
