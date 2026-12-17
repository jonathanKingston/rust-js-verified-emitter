#!/bin/sh
# Create a new, disposable output directory. Never writes repository assets.
set -eu
if [ "$#" -ne 4 ]; then
    echo "usage: $0 /absolute/host-lineage-checkout /absolute/charon /absolute/git-repo-with-pages-object /absolute/new-output-directory" >&2
    exit 2
fi
base=$1
charon=$2
pages=$3
out=$4
source=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
pages_ref=6051a894bd3478ced6223a2ad62812211d071b62
host_ref=4ec706c5b384cfdb6245b71d210e5f0137c1d2c4
test "$(git -C "$base" rev-parse HEAD)" = "$host_ref"
test -z "$(git -C "$base" status --porcelain --untracked-files=no)"
bin="${VETCH_COMPILER_BIN_DIR:-$base/emitter/target/debug}"
mkdir "$out"
cd "$out"
for file in island.rs kernel.rs host.json emitted-index.html; do cp "$source/$file" .; done
export RUSTUP_TOOLCHAIN=nightly-2026-11-25 RUST_LOG=warn
python3 "$source/gen_terrain.py" > terrain.rs
"$bin/browser-host-bindgen" host.json --rust-declarations host_imports.rs
build() {
    python3 "$base/tools/build_demo.py" island.rs island.mjs --browser-bindings host.json \
      --browser-output host.mjs --charon "$charon" --emitter "$bin/llbc-emit-js" \
      --browser-bindgen "$bin/browser-host-bindgen" "$@"
}
build
build --check
for file in index.html route.mjs route.wasm route.css route.rs; do
  git -C "$pages" show "$pages_ref:island-routes/$file" > "$file"
done
for file in vetch.css site-header.css vetch-pod.svg vetch-wordmark.svg LICENSE.txt; do
  git -C "$pages" show "$pages_ref:$file" > "$file"
done
git -C "$pages" show "$pages_ref:dither/scalar.mjs" > scalar.mjs
shasum -a 256 -c "$source/generated.sha256"
