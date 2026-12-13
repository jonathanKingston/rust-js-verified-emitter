#!/usr/bin/env bash
# Decide which CI tiers run for this event; see CI.md, "CI tiers".
# Writes code=true|false and full=true|false to $GITHUB_OUTPUT (stdout otherwise).
#   code: anything other than documentation changed, so the quick tier runs.
#   full: the ~85-minute pinned gate runs (currently whenever code is true).
set -euo pipefail

out=${GITHUB_OUTPUT:-/dev/stdout}
zero=0000000000000000000000000000000000000000

# Markdown and images are documentation, except under crates/: core-ir's
# README.md is compiled into its rustdoc, so crate docs run doctests.
is_docs() {
    case $1 in
        crates/*) return 1 ;;
        *.md | *.png | *.jpg | *.svg) return 0 ;;
        *) return 1 ;;
    esac
}

changed=()
case $EVENT in
    pull_request)
        mapfile -t changed < <(git diff --name-only "$BASE_SHA...$HEAD_SHA")
        ;;
    push)
        if [[ -n ${BEFORE-} && $BEFORE != "$zero" ]] && git cat-file -e "$BEFORE^{commit}" 2>/dev/null; then
            mapfile -t changed < <(git diff --name-only "$BEFORE" "$AFTER")
        else
            changed=(unknown-history)
        fi
        ;;
    *)
        # Manual dispatch always runs everything.
        changed=(manual-dispatch)
        ;;
esac

code=false
for path in "${changed[@]}"; do
    if ! is_docs "$path"; then
        code=true
        echo "Non-documentation change: $path"
        break
    fi
done
if [[ $code == false ]]; then
    echo "Only documentation changed (${#changed[@]} files); skipping both tiers."
fi

full=$code

echo "code=$code full=$full"
{
    echo "code=$code"
    echo "full=$full"
} >> "$out"
