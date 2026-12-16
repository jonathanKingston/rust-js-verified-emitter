#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
n=0
for classification in success failure cancelled skipped ""; do
    for code in true false ""; do
        for full in true false ""; do
            for quick in success failure cancelled skipped ""; do
                for pinned in success failure cancelled skipped ""; do
                    expected=fail
                    if [[ $classification == success && $code == "$full" ]]; then
                        if [[ $code == false && $quick == skipped && $pinned == skipped ]] ||
                           [[ $code == true && $quick == success && $pinned == success ]]; then
                            expected=pass
                        fi
                    fi
                    route=
                    if [[ $code == true ]]; then route=full; fi
                    if bash "$here/ci_merge_gate.sh" "$classification" "$code" "$full" "$quick" "$pinned" "$route" skipped false skipped >/dev/null 2>&1; then
                        actual=pass
                    else
                        actual=fail
                    fi
                    if [[ $actual != "$expected" ]]; then
                        printf 'Expected %s, got %s for <%s,%s,%s,%s,%s>\n' \
                            "$expected" "$actual" "$classification" "$code" "$full" "$quick" "$pinned" >&2
                        exit 1
                    fi
                    ((n+=1))
                done
            done
        done
    done
done
check() {
    local expected=$1 actual=fail
    shift
    if bash "$here/ci_merge_gate.sh" "$@" >/dev/null 2>&1; then actual=pass; fi
    [[ $actual == "$expected" ]] || { printf 'Unexpected verdict: %s (%s)\n' "$actual" "$*" >&2; exit 1; }
    ((n+=1))
}
check pass success true true success skipped browser-proofs success false skipped
for area in failure cancelled skipped ''; do
    check fail success true true success skipped browser-proofs "$area" false skipped
done
check fail success true true success skipped full success false skipped
check fail success true true success skipped '' success false skipped
check fail success true true success success browser-proofs success false skipped
check fail success true true failure skipped browser-proofs success false skipped
check fail success true true success success full success false skipped
check fail success false false skipped skipped browser-proofs success false skipped
printf 'Checked %s verdict combinations\n' "$n"

for site in true false ""; do
    for website in success failure cancelled skipped ""; do
        for lane in docs compiler; do
            if [[ $lane == docs ]]; then
                set -- success false false skipped skipped "" skipped
            else
                set -- success true true success success full skipped
            fi
            expected=fail
            if [[ $site:$website == true:success || $site:$website == false:skipped ]]; then
                expected=pass
            fi
            if bash "$here/ci_merge_gate.sh" "$@" "$site" "$website" >/dev/null 2>&1; then
                actual=pass
            else
                actual=fail
            fi
            [[ $actual == "$expected" ]] || exit 1
            ((n+=1))
        done
    done
done
check fail success true true success skipped browser-proofs success true success
check fail success true true success success full skipped true failure
check fail success false false skipped skipped "" skipped true failure
check fail success false false skipped skipped "" skipped false
printf 'Checked %s verdict combinations total\n' "$n"
