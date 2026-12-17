#!/usr/bin/env bash
# Given the classifier outputs and job conclusions, decide one required check.
set -euo pipefail

# The full gate runs on two runners ("Pinned Linux verification" and
# "Pinned Linux certificates"); both must reach the same conclusion.
if [[ ${8-missing} != "${5-}" ]]; then
    echo "Certificate shard '${8-missing}' does not match the full gate '${5-}'." >&2
    exit 1
fi

if [[ ${1-} != success ]]; then
    echo "Classification did not pass (${1:-missing})." >&2
    exit 1
fi

case "${2-}:${3-}:${4-}:${5-}:${6-}:${7-}" in
    false:false:skipped:skipped::skipped)
        echo "Merge gate passed: documentation-only change, both tiers skipped."
        ;;
    true:true:success:success:full:skipped)
        echo "Merge gate passed: both verification tiers succeeded."
        ;;
    true:true:success:skipped:browser-proofs:success)
        echo "Merge gate passed: quick checks and browser proof area succeeded."
        ;;
    *)
        printf 'Merge gate refused: code=%s full=%s quick=%s pinned=%s route=%s area=%s\n' \
            "${2:-missing}" "${3:-missing}" "${4:-missing}" "${5:-missing}" "${6:-missing}" "${7:-missing}" >&2
        exit 1
        ;;
esac
