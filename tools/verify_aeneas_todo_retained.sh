#!/usr/bin/env bash
# Run the original browser app's Aeneas fixture checks with the independently
# replayed source, host witnesses and whole mount closure supplied by the driver.
set -euo pipefail

if [[ $# != 2 ]]; then
    echo 'usage: bash tools/verify_aeneas_todo_retained.sh CARGO_TARGET_DIR NEW_OUTPUT_DIR' >&2
    exit 2
fi
target=$1
output=$2
: "${AENEAS_CHANGE_SET_ALL_ARTIFACTS:?needs the original checked Change/Set All inputs}"
: "${AENEAS_DOUBLE_CLICK_ARTIFACTS:?needs the original checked DoubleClick inputs}"
: "${AENEAS_MOUNT_RUST:?needs the exact original Rust model recorded in the mount certificate}"
: "${AENEAS_MOUNT_CLOSURE:?needs the original mount source and exact-byte replay}"
: "${AENEAS_MOUNT_CHECKED_CLOSURE:?needs the independent mount closure reference}"
mkdir "$output"
output=$(cd "$output" && pwd)
mkdir "$output/mount" "$output/events" "$output/application"

test_frozen() {
    cargo test --locked --manifest-path emitter/Cargo.toml --target-dir "$target" \
        --lib -- --ignored --test-threads=1 "$@"
}
AENEAS_COMBINED_OUTPUT="$output/events" test_frozen \
    aeneas_set_all_uses_the_original_live_change_caller \
    aeneas_double_click_uses_the_real_live_renderer \
    unchanged_on_event_exports_all_seven_checked_arms
AENEAS_MOUNT_OUT="$output/mount" test_frozen original_scoped_mount_assembles
AENEAS_MOUNT_OUT="$output/application" test_frozen unchanged_aeneas_application_assembles_all_three_exports
