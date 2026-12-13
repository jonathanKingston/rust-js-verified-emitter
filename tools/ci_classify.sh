#!/usr/bin/env bash
# Decide which CI tiers run for this event; see CI.md, "CI tiers".
# Writes code=true|false and full=true|false to $GITHUB_OUTPUT (stdout otherwise).
#   code: anything other than documentation changed, so the quick tier runs.
#   full: the ~85-minute pinned gate runs.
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
    schedule)
        # Nightly full gate on main only when main moved in the last day.
        if [[ -n $(git log -1 --since=25.hours --format=%H HEAD) ]]; then
            changed=(recent-main-commits)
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

full=false
if [[ $code == true ]]; then
    case $EVENT in
        pull_request)
            if [[ ${FULL_LABEL-} == true ]]; then
                full=true
            elif [[ $BASE_REF == main && ${DRAFT-} != true ]]; then
                full=true
            fi
            ;;
        push) full=false ;;
        *) full=true ;;
    esac
fi

echo "code=$code full=$full"
{
    echo "code=$code"
    echo "full=$full"
} >> "$out"
