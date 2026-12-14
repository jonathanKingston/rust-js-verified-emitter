#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$PWD/../../target/commonmark"
site="$PWD/../../dist/commonmark-lab"
mkdir -p "$t" "$site"
pin=62c16beb92b83f68c9924c5bb05eff1d684e1c0a
[[ $(charon version) == *e24d723784bbaf54f33165d3b50ef1fe056de168* ]]
[[ $(wasm-opt --version) == *version_134.a* ]]
: "${WASI_SDK_PATH:?use WASI SDK 27}"
if ! git cat-file -e "$pin^{commit}" 2>/dev/null; then
    git fetch origin "$pin"
fi
# Extract tracked compiler sources only, never check out or patch the PR.
mkdir -p "$t/$pin"
git -C ../.. archive "$pin" experiments/shared-bytecode crates emitter Cargo.toml Cargo.lock counter-host-bindings.json |
    tar -x -C "$t/$pin"
vm="$t/$pin/experiments/shared-bytecode"
cargo build --locked --manifest-path ../../emitter/Cargo.toml --bin llbc-emit-js --target-dir "$t/compiler"
charon rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
    --dest-file="$t/engine.llbc" -- --crate-type=lib --edition=2024 -C overflow-checks=on engine/engine.rs
"$t/compiler/debug/llbc-emit-js" "$t/engine.llbc" "$t/engine.mjs" engine/bindings.json
cp engine/{memory,scalar,vm}.mjs "$t/"
python3 engine/entities.py "$site/entities.bin"
echo "4c5b0e7b3f537a0e8ce7867bd7456f01c2abf57551dbd16eb09c8cd1665b81f6  $site/entities.bin" | shasum -a 256 -c -
python3 engine/assemble.py "$t/engine.llbc" "$site/engine.bin"
python3 engine/extend.py "$vm/runtime" "$t"
rustc --edition 2024 -O -C overflow-checks=on engine/native.rs -o "$t/native"
wasm() {
    rustc --edition 2024 --target wasm32-unknown-unknown --crate-type cdylib \
        -C opt-level=z -C panic=abort -C strip=symbols -C lto "$@"
}
wasm -C overflow-checks=on engine/native.rs -o "$t/direct.wasm"
wasm "$t/wasm.rs" -o "$t/runtime.wasm"
wasm-opt -Oz --all-features --converge "$t/direct.wasm" -o "$site/direct.wasm"
wasm-opt -Oz --all-features --converge "$t/runtime.wasm" -o "$site/vm.wasm"

download() {
    if [[ ! -f "$t/$1" ]]; then curl -fsSL --retry 3 "$2" -o "$t/$1"; fi
    echo "$3  $t/$1" | shasum -a 256 -c -
}
download spec.json https://spec.commonmark.org/0.31.2/spec.json \
    d431b29d97b6f73e69d547109cf5081578fac931e72afe95639ebe766c1b2a20
download cmark.tar.gz https://codeload.github.com/commonmark/cmark/tar.gz/refs/tags/0.31.1 \
    3da93db5469c30588cfeb283d9d62edfc6ded9eb0edc10a4f5bbfb7d722ea802
tar -xzf "$t/cmark.tar.gz" -C "$t"
(
    cd "$t/cmark-0.31.1/src"
    echo '#define CMARK_EXPORT' > cmark_export.h
    sed 's/@PROJECT_VERSION_MAJOR@/0/g;s/@PROJECT_VERSION_MINOR@/31/g;s/@PROJECT_VERSION_PATCH@/1/g' \
        cmark_version.h.in > cmark_version.h
    "$WASI_SDK_PATH/bin/clang" -Oz -flto -DNDEBUG -I. -mexec-model=reactor \
        -Wl,--strip-all,--export=cmark_markdown_to_html,--export=free,--export=malloc \
        blocks.c buffer.c cmark.c cmark_ctype.c houdini*.c html.c inlines.c iterator.c \
        node.c references.c scanners.c utf8.c -o "$t/cmark.wasm"
)
wasm-opt -Oz --enable-bulk-memory --enable-sign-ext --enable-nontrapping-float-to-int --converge "$t/cmark.wasm" -o "$site/cmark.wasm"
cp receipt.json "$t/spec.json" renderer.rs engine/engine.rs engine/native.rs index.html app.mjs style.css cases.json limits.json "$site/"
cat "$t/cmark-0.31.1/COPYING" node_modules/{commonmark,entities,mdurl}/LICENSE ../../LICENSE engine/LICENSE-UNICODE > "$site/licenses.txt"
cat "$(python3 -c 'import sysconfig;print(sysconfig.get_path("stdlib"))')/LICENSE.txt" >> "$site/licenses.txt"
node bundle.mjs "$t" "$site"
