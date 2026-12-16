// Generated from Charon LLBC.
import { binding_load as $host36 } from "./tab-audio-host.mjs";

import { binding_text as $host40 } from "./tab-audio-host.mjs";

import { binding_disabled as $host41 } from "./tab-audio-host.mjs";

import { binding_length as $host54 } from "./tab-audio-host.mjs";

import { binding_item as $host55 } from "./tab-audio-host.mjs";

import { binding_stop_track as $host59 } from "./tab-audio-host.mjs";

import { binding_release as $host38 } from "./tab-audio-host.mjs";

import { binding_all_tracks as $host53 } from "./tab-audio-host.mjs";

import { binding_store as $host37 } from "./tab-audio-host.mjs";

import { binding_remove_listener as $host69 } from "./tab-audio-host.mjs";

import { binding_disconnected as $host66 } from "./tab-audio-host.mjs";

import { binding_stage_update as $host46 } from "./tab-audio-host.mjs";

import { binding_hidden as $host42 } from "./tab-audio-host.mjs";

import { binding_close_context as $host67 } from "./tab-audio-host.mjs";

import { binding_find as $host39 } from "./tab-audio-host.mjs";

import { binding_supports_picker as $host48 } from "./tab-audio-host.mjs";

import { binding_supports_audio as $host49 } from "./tab-audio-host.mjs";

import { binding_create_stage as $host45 } from "./tab-audio-host.mjs";

import { binding_click as $host43 } from "./tab-audio-host.mjs";

import { binding_pagehide as $host44 } from "./tab-audio-host.mjs";

import { binding_choose as $host50 } from "./tab-audio-host.mjs";

import { binding_video_tracks as $host51 } from "./tab-audio-host.mjs";

import { binding_settings as $host56 } from "./tab-audio-host.mjs";

import { binding_is_tab as $host57 } from "./tab-audio-host.mjs";

import { binding_audio_tracks as $host52 } from "./tab-audio-host.mjs";

import { binding_is_live as $host58 } from "./tab-audio-host.mjs";

import { binding_new_context as $host60 } from "./tab-audio-host.mjs";

import { binding_new_source as $host61 } from "./tab-audio-host.mjs";

import { binding_new_analyser as $host62 } from "./tab-audio-host.mjs";

import { binding_analyser_fft as $host63 } from "./tab-audio-host.mjs";

import { binding_analyser_smoothing as $host64 } from "./tab-audio-host.mjs";

import { binding_connect as $host65 } from "./tab-audio-host.mjs";

import { binding_listen_ended as $host68 } from "./tab-audio-host.mjs";

import { binding_resume as $host70 } from "./tab-audio-host.mjs";

import { binding_request_frame as $host47 } from "./tab-audio-host.mjs";

import { binding_error_named as $host71 } from "./tab-audio-host.mjs";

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

function $f22(v1, v2, v3) {
  let v0, v4, v5, v6, v7, v8, v9, v10, v11, v12;
  v5 = $host36(1);
  v6 = v1;
  v4 = $host40(v5, v6);
  v8 = $host36(2);
  v9 = v2;
  v7 = $host40(v8, v9);
  v11 = $host36(1);
  v12 = v3;
  v10 = $host41(v11, v12);
  v0 = undefined;
  return v0;
}

function $f23(v1) {
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18;
  v2 = 0;
  v4 = v1;
  v3 = $host54(v4);
  $loop0: while (true) {
    v6 = v2;
    v7 = v3;
    v5 = v6 !== v7;
    if (v5) {
      v9 = v1;
      v10 = v2;
      v8 = $host55(v9, v10);
      v12 = v8;
      v11 = $host59(v12);
      v14 = v8;
      v13 = $host38(v14);
      v16 = v2;
      v15 = (v16 + 1 >>> 0);
      v2 = v15;
      continue $loop0;
    } else {
      break $loop0;
    }
  }
  v18 = v1;
  v17 = $host38(v18);
  v0 = undefined;
  return v0;
}

function $f24(v1) {
  let v0, v2, v3, v4, v5, v6;
  v4 = v1;
  v3 = $host53(v4);
  v2 = $f23(v3);
  v6 = v1;
  v5 = $host38(v6);
  v0 = undefined;
  return v0;
}

function $f25(v1) {
  let v0, v2, v3, v4, v5, v6;
  v4 = v1;
  v3 = $host36(v4);
  v2 = $host38(v3);
  v6 = v1;
  v5 = $host37(v6, 0);
  v0 = undefined;
  return v0;
}

function $f26(v1, v2) {
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30;
  v6 = v1;
  v5 = $f21(v6);
  v4 = (v5 + 4 >>> 0);
  v3 = $host37(0, v4);
  v8 = $host36(10);
  v7 = $host69(v8);
  v9 = $host37(10, 0);
  v11 = $host36(5);
  v10 = $f24(v11);
  v12 = $host37(5, 0);
  v13 = $f25(6);
  v15 = $host36(8);
  v14 = $host66(v15);
  v17 = $host36(9);
  v16 = $host66(v17);
  v19 = $host36(4);
  v18 = $host46(v19, 0, false);
  v21 = $host36(3);
  v20 = $host42(v21, true);
  v22 = $f25(8);
  v23 = $f25(9);
  v25 = $host36(7);
  v24 = $host67(v25);
  v26 = $f25(7);
  v29 = "Share tab audio";
  v28 = v29;
  v30 = v2;
  v27 = $f22(v28, v30, false);
  v0 = undefined;
  return v0;
}

function $f27() {
  let v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37;
  v4 = "#share-tab";
  v3 = v4;
  v2 = $host39(v3);
  v1 = $host37(1, v2);
  v8 = "#tab-audio-status";
  v7 = v8;
  v6 = $host39(v7);
  v5 = $host37(2, v6);
  v12 = "#tab-spectrum-panel";
  v11 = v12;
  v10 = $host39(v11);
  v9 = $host37(3, v10);
  v13 = $host48();
  if (v13) {
    v14 = $host49();
    if (v14) {
      v17 = "#tab-spectrum";
      v16 = v17;
      v15 = $host39(v16);
      v20 = v15;
      v19 = $host45(v20);
      v18 = $host37(4, v19);
      v22 = v15;
      v21 = $host38(v22);
      v25 = $host36(1);
      v24 = $host43(v25);
      v23 = $host38(v24);
      v27 = $host44();
      v26 = $host38(v27);
      v30 = "Share tab audio";
      v29 = v30;
      v32 = "See a live spectrum without recording the tab.";
      v31 = v32;
      v28 = $f22(v29, v31, false);
      v0 = undefined;
      return v0;
    } else {
    }
  } else {
  }
  v35 = "Share tab audio";
  v34 = v35;
  v37 = "Tab audio needs a supported desktop browser. You can still add audio files.";
  v36 = v37;
  v33 = $f22(v34, v36, true);
  v0 = undefined;
  return v0;
}

function $f28() {
  let v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23;
  v1 = $host36(0);
  v4 = v1;
  v3 = $f20(v4);
  v2 = v3 === 0;
  if (v2) {
  } else {
    v19 = v1;
    v18 = $f20(v19);
    v17 = ((v18 & 2) >>> 0);
    v16 = v17 !== 0;
    if (v16) {
      v21 = v1;
      v23 = "Tab sharing stopped.";
      v22 = v23;
      v20 = $f26(v21, v22);
      v0 = undefined;
    } else {
      v0 = undefined;
    }
    return v0;
  }
  v7 = v1;
  v6 = ((v7 | 1) >>> 0);
  v5 = $host37(0, v6);
  v10 = "Share tab audio";
  v9 = v10;
  v12 = "Choose a browser tab and turn on tab audio.";
  v11 = v12;
  v8 = $f22(v9, v11, true);
  v15 = v1;
  v14 = $f21(v15);
  v13 = $host50(v14);
  v0 = undefined;
  return v0;
}

function $f29() {
  let v0, v1, v2, v3, v4, v5, v6, v7, v8;
  v1 = $host36(0);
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
  v5 = $f26(v6, v7);
  v0 = undefined;
  return v0;
}

function $f30(v1, v2) {
  $u32(v1);
  $u32(v2);
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105;
  v3 = $host36(0);
  v6 = v3;
  v5 = $f20(v6);
  v4 = v5 !== 1;
  if (v4) {
    v12 = v2;
    v11 = $f24(v12);
    v0 = undefined;
  } else {
    v9 = v3;
    v8 = $f21(v9);
    v10 = v1;
    v7 = v8 !== v10;
    if (v7) {
      v12 = v2;
      v11 = $f24(v12);
      v0 = undefined;
    } else {
      v14 = v2;
      v13 = $host37(5, v14);
      v16 = v2;
      v15 = $host51(v16);
      v17 = false;
      v20 = v15;
      v19 = $host54(v20);
      v18 = v19 === 1;
      if (v18) {
        v22 = v15;
        v21 = $host55(v22, 0);
        v24 = v21;
        v23 = $host56(v24);
        v26 = v23;
        v25 = $host57(v26);
        v17 = v25;
        v28 = v23;
        v27 = $host38(v28);
        v30 = v21;
        v29 = $host38(v30);
      } else {
      }
      v32 = v15;
      v31 = $f23(v32);
      v33 = v17;
      if (v33) {
        v39 = v2;
        v38 = $host52(v39);
        v40 = 0;
        v43 = v38;
        v42 = $host54(v43);
        v41 = v42 === 1;
        if (v41) {
          v45 = v38;
          v44 = $host55(v45, 0);
          v40 = v44;
        } else {
        }
        v47 = v38;
        v46 = $host38(v47);
        v49 = v40;
        v48 = $host37(6, v49);
        v51 = v40;
        v50 = $host58(v51);
        if (v50) {
          v58 = v1;
          v57 = ((v58 | 2) >>> 0);
          v56 = $host37(0, v57);
          v61 = "Stop sharing";
          v60 = v61;
          v63 = "Starting tab audio…";
          v62 = v63;
          v59 = $f22(v60, v62, false);
          v64 = $host60();
          v66 = v64;
          v65 = $host37(7, v66);
          v68 = v64;
          v69 = v2;
          v67 = $host61(v68, v69);
          v71 = v67;
          v70 = $host37(8, v71);
          v73 = v64;
          v72 = $host62(v73);
          v75 = v72;
          v74 = $host37(9, v75);
          v77 = v67;
          v76 = v77 === 0;
          if (v76) {
            v81 = v3;
            v83 = "Could not start tab audio. Try sharing a tab with audio.";
            v82 = v83;
            v80 = $f26(v81, v82);
            v0 = undefined;
          } else {
            v79 = v72;
            v78 = v79 === 0;
            if (v78) {
              v81 = v3;
              v83 = "Could not start tab audio. Try sharing a tab with audio.";
              v82 = v83;
              v80 = $f26(v81, v82);
              v0 = undefined;
            } else {
              v85 = v72;
              v84 = $host63(v85, 1024);
              v87 = v72;
              v86 = $host64(v87, 0.62);
              v89 = v67;
              v90 = v72;
              v88 = $host65(v89, v90);
              v92 = v88;
              v91 = v92 === 0;
              if (v91) {
              } else {
                v98 = v88;
                v97 = $host38(v98);
                v101 = v40;
                v102 = v1;
                v100 = $host68(v101, v102);
                v99 = $host37(10, v100);
                v104 = v64;
                v105 = v1;
                v103 = $host70(v104, v105);
                v0 = undefined;
                return v0;
              }
              v94 = v3;
              v96 = "Could not start tab audio. Try sharing a tab with audio.";
              v95 = v96;
              v93 = $f26(v94, v95);
              v0 = undefined;
            }
          }
        } else {
          v53 = v3;
          v55 = "No tab audio was shared. Use a browser that supports tab audio and turn it on in the sharing picker.";
          v54 = v55;
          v52 = $f26(v53, v54);
          v0 = undefined;
        }
      } else {
        v35 = v3;
        v37 = "Choose a browser tab, not a window or screen.";
        v36 = v37;
        v34 = $f26(v35, v36);
        v0 = undefined;
      }
    }
  }
  return v0;
}

function $f31(v1) {
  $u32(v1);
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27;
  v2 = $host36(0);
  v5 = v2;
  v4 = $f20(v5);
  v3 = v4 !== 2;
  if (v3) {
  } else {
    v8 = v2;
    v7 = $f21(v8);
    v9 = v1;
    v6 = v7 !== v9;
    if (v6) {
    } else {
      v11 = $host36(6);
      v10 = $host58(v11);
      if (v10) {
        v14 = v1;
        v13 = ((v14 | 3) >>> 0);
        v12 = $host37(0, v13);
        v16 = $host36(3);
        v15 = $host42(v16, false);
        v19 = "Stop sharing";
        v18 = v19;
        v21 = "Live tab audio. Nothing is recorded or added to the mix.";
        v20 = v21;
        v17 = $f22(v18, v20, false);
        v23 = v1;
        v22 = $f32(v23);
        v0 = undefined;
      } else {
        v25 = v2;
        v27 = "Tab sharing stopped.";
        v26 = v27;
        v24 = $f26(v25, v26);
        v0 = undefined;
      }
      return v0;
    }
  }
  v0 = undefined;
  return v0;
}

function $f32(v1) {
  $u32(v1);
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14;
  v2 = $host36(0);
  v5 = v2;
  v4 = $f20(v5);
  v3 = v4 === 3;
  if (v3) {
    v8 = v2;
    v7 = $f21(v8);
    v9 = v1;
    v6 = v7 === v9;
    if (v6) {
      v11 = $host36(4);
      v12 = $host36(9);
      v10 = $host46(v11, v12, true);
      v14 = v1;
      v13 = $host47(v14);
      v0 = undefined;
      return v0;
    } else {
    }
  } else {
  }
  v0 = undefined;
  return v0;
}

function $f33(v1) {
  $u32(v1);
  let v0, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14;
  v2 = $host36(0);
  v6 = v2;
  v5 = $f20(v6);
  v4 = ((v5 & 2) >>> 0);
  v3 = v4 !== 0;
  if (v3) {
    v9 = v2;
    v8 = $f21(v9);
    v10 = v1;
    v7 = v8 === v10;
    if (v7) {
      v12 = v2;
      v14 = "Tab sharing stopped.";
      v13 = v14;
      v11 = $f26(v12, v13);
      v0 = undefined;
      return v0;
    } else {
    }
  } else {
  }
  v0 = undefined;
  return v0;
}

function $f34(v1, v2) {
  $u32(v1);
  $u32(v2);
  let v0, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32;
  v3 = $host36(0);
  v7 = v3;
  v6 = $f20(v7);
  v5 = v6 === 1;
  if (v5) {
    v9 = v2;
    v11 = "NotAllowedError";
    v10 = v11;
    v8 = $host71(v9, v10);
    if (v8) {
      v4 = true;
    } else {
      v12 = v2;
      v14 = "AbortError";
      v13 = v14;
      v4 = $host71(v12, v13);
    }
  } else {
    v4 = false;
  }
  v16 = v2;
  v15 = $host38(v16);
  v19 = v3;
  v18 = $f20(v19);
  v17 = v18 === 0;
  if (v17) {
  } else {
    v22 = v3;
    v21 = $f21(v22);
    v23 = v1;
    v20 = v21 !== v23;
    if (v20) {
    } else {
      v24 = v4;
      if (v24) {
        v26 = v3;
        v28 = "No tab shared.";
        v27 = v28;
        v25 = $f26(v26, v27);
        v0 = undefined;
      } else {
        v30 = v3;
        v32 = "Could not start tab audio. Try sharing a tab with audio.";
        v31 = v32;
        v29 = $f26(v30, v31);
        v0 = undefined;
      }
      return v0;
    }
  }
  v0 = undefined;
  return v0;
}

export { $f27 as mount, $f28 as toggle, $f29 as cancel, $f30 as picked, $f31 as resumed, $f32 as frame, $f33 as ended, $f34 as failed };
