#!/usr/bin/env bash
# Decide which CI tiers run for this event; see CI.md, "CI tiers".
# Writes code=true|false and full=true|false to $GITHUB_OUTPUT (stdout otherwise).
#   code: anything other than documentation changed, so the quick tier runs.
#   full: the pinned full gate runs. Pushes, dispatches and any pull request
#         that changes something no proof area owns (tools/ci_areas.py).
#   areas: JSON list of proof areas a pull request runs instead of the full gate.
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

# Accept only event commit IDs. Empty operands in A...B imply HEAD.
valid_sha() {
    [[ $1 =~ ^[0-9a-f]{40}$ && $1 != "$zero" ]] &&
        git cat-file -e "$1^{commit}" 2>/dev/null
}

# Check Git's status before consuming any paths. A failed diff may emit
# partial output. Disable rename detection to classify both paths.
changed=(unknown-history)
classify_diff() {
    local paths
    paths=$(mktemp)
    if git diff --no-renames --name-only -z "$@" -- >"$paths"; then
        mapfile -d '' -t changed <"$paths"
    fi
    rm -f "$paths"
}

case ${EVENT-} in
    pull_request)
        if valid_sha "${BASE_SHA-}" && valid_sha "${HEAD_SHA-}"; then
            classify_diff "$BASE_SHA...$HEAD_SHA"
        fi
        ;;
    push)
        if valid_sha "${BEFORE-}" && valid_sha "${AFTER-}"; then
            classify_diff "$BEFORE" "$AFTER"
        fi
        ;;
    *)
        changed=(manual-dispatch)
        ;;
esac

code=false
for path in "${changed[@]}"; do
    if ! is_docs "$path"; then
        code=true
        printf 'Non-documentation change: %q\n' "$path"
        break
    fi
done
if [[ $code == false ]]; then
    echo "Only documentation changed (${#changed[@]} files); skipping both tiers."
fi

full=$code
areas='[]'
# Pull requests that only touch proof areas run those areas, not the full gate.
# Pushes to main and manual runs always run the full gate. Any failure here
# falls back to the full gate.
if [[ $code == true && ${EVENT-} == pull_request && ${changed[0]} != unknown-history ]]; then
    app=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
    if selection=$(python3 "$app/tools/ci_areas.py" "${changed[@]}"); then
        selected_full=$(sed -n 's/^full=\(true\|false\)$/\1/p' <<<"$selection")
        selected_areas=$(sed -n 's/^areas=\(\[.*\]\)$/\1/p' <<<"$selection")
        if [[ -n $selected_full && -n $selected_areas ]]; then
            full=$selected_full
            areas=$selected_areas
        fi
    fi
fi

echo "code=$code full=$full areas=$areas"
{
    echo "code=$code"
    echo "full=$full"
    echo "areas=$areas"
} >> "$out"
