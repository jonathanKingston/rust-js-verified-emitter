#!/usr/bin/env bash
# Given the classifier outputs and job conclusions, decide one required check.
set -euo pipefail

if [[ ${1-} != success ]]; then
    echo "Classification did not pass (${1:-missing})." >&2
    exit 1
fi

case "${8-}:${9-}" in
    true:success|false:skipped) ;;
    *)
        printf 'Merge gate refused: site=%s website=%s\n' "${8:-missing}" "${9:-missing}" >&2
        exit 1
        ;;
esac

case "${2-}:${3-}:${4-}:${5-}:${6-}:${7-}" in
    false:false:skipped:skipped::skipped)
        echo "Merge gate passed: compiler checks intentionally skipped; website verdict valid."
        ;;
    true:true:success:success:full:skipped)
        echo "Merge gate passed: both verification tiers succeeded."
        ;;
    true:true:success:skipped:browser-proofs:success)
        [[ $8 == false ]] || { echo "Merge gate refused: mixed changes require full verification." >&2; exit 1; }
        echo "Merge gate passed: quick checks and browser proof area succeeded."
        ;;
    *)
        printf 'Merge gate refused: code=%s full=%s quick=%s pinned=%s route=%s area=%s\n' \
            "${2:-missing}" "${3:-missing}" "${4:-missing}" "${5:-missing}" "${6:-missing}" "${7:-missing}" >&2
        exit 1
        ;;
esac
