#!/usr/bin/env bash
# Re-run the Lean proof-coverage ratchet on a pull request merged with the
# current main, right before merging it. CI runs the ratchet against main as it
# was when the PR was last pushed, so a PR whose CI predates a newer main (or
# the ratchet itself) can still break main. Takes seconds; needs no Lean.
#
# usage: tools/premerge_proof_check.sh PR_NUMBER [REMOTE]
set -euo pipefail
pr=${1:?usage: premerge_proof_check.sh PR_NUMBER [REMOTE]}
remote=${2:-origin}
root=$(git rev-parse --show-toplevel)
work=$(mktemp -d)
trap 'git -C "$root" worktree remove --force "$work" >/dev/null 2>&1 || true; rm -rf "$work"' EXIT

git -C "$root" fetch --quiet "$remote" main
base=$(git -C "$root" rev-parse FETCH_HEAD)
git -C "$root" fetch --quiet "$remote" "pull/$pr/head"
head=$(git -C "$root" rev-parse FETCH_HEAD)
git -C "$root" worktree add --quiet --detach "$work" "$head"
if ! git -C "$work" -c user.name=premerge -c user.email=premerge@localhost \
        merge --quiet --no-edit "$base" >/dev/null; then
    echo "PR $pr does not merge cleanly with $remote/main; merge main into it first." >&2
    exit 1
fi
python3 "$work/tools/proof_coverage.py" --base "$base"
