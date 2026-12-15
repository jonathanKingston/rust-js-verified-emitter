#!/usr/bin/env bash
# Run the real classifier on synthetic PR and push histories.
set -euo pipefail
script=$(cd "$(dirname "$0")" && pwd)/ci_classify.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
git init -q
git config user.name Test
git config user.email test@example.invalid
git config diff.renames true
commit() {
    git add -A
    git -c commit.gpgsign=false commit -qm fixture
    git rev-parse HEAD
}
echo 'fn main() {}' >main.rs
a=$(commit)
mv main.rs main.md
b=$(commit)
echo doc >>main.md
c=$(commit)
mkdir crates
mv main.md crates/README.md
d=$(commit)
mv crates/README.md public.md
f=$(commit)
mv public.md main.rs
g=$(commit)
git checkout -q --orphan unrelated
echo doc >other.md
e=$(commit)
git checkout -q "$g"
mkdir proof
echo 'def x := 1' >proof/BrowserRuntime.lean
h=$(commit)
echo 'def x := 2' >proof/BrowserRuntime.lean
echo doc >>public.md
i=$(commit)
echo 'fn main() {}' >>main.rs
j=$(commit)

failed=0
check() {
    # Pull requests touching only proof areas run those areas; pushes run everything.
    local name=$1 expected=$2 from=$3 to=$4 pr_full=${5:-$2} pr_areas=${6:-[]} event full areas
    for event in push pull_request; do
        full=$expected areas='[]'
        if [[ $event == pull_request ]]; then full=$pr_full areas=$pr_areas; fi
        : >out
        if EVENT=$event BASE_SHA=$from HEAD_SHA=$to BEFORE=$from AFTER=$to \
            GITHUB_OUTPUT="$tmp/out" bash "$script" >log 2>&1 &&
            printf 'code=%s\nfull=%s\nareas=%s\n' "$expected" "$full" "$areas" | cmp -s - out; then
            echo "PASS $event $name"
        else
            echo "FAIL $event $name"
            cat log
            failed=1
        fi
    done
}
check missing-base true 1111111111111111111111111111111111111111 "$c"
check missing-head true "$b" 1111111111111111111111111111111111111111
check zero true 0000000000000000000000000000000000000000 "$c"
check empty-base true '' "$c"
check empty-head true "$b" ''
check null true null "$c"
check tree true "$(git rev-parse "$b^{tree}")" "$c"
check invalid true HEAD "$c"
check source true "$a" "$b"
check destination true "$f" "$g"
check crate-source true "$d" "$f"
check crate-destination true "$c" "$d"
check docs false "$b" "$c"
check unrelated true "$a" "$e"
check area-add true "$g" "$h" false '["browser-proofs"]'
check area-and-docs true "$h" "$i" false '["browser-proofs"]'
check area-and-code true "$i" "$j"
exit "$failed"
