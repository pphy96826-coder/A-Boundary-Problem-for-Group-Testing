#!/bin/sh
# Pass the .gz file as an argument if the independent audit is relocated.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
archive=${1:-"$here/../strategy.tree.gz"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sha256() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | cut -d' ' -f1
    else
        shasum -a 256 "$1" | cut -d' ' -f1
    fi
}
digest=$(sha256 "$archive")
printf 'Archive SHA-256 %s\n' "$digest"
case "$digest" in
    f67238dd6502c9e20b5850e278302dca85d4c83f0113befd80371f5186617d47)
        raw=798c030294f9cf7ae77df8910f191828afa6e879e56ac116c387b5cfac583cbf
        expected=expected.txt
        set --
        ;;
    c0cec6bad425b98f5d4dcd0a0c07ffc334745ee13427bff62f0d49ee01b0e771)
        raw=8ff78070ca1adc7b959420997fbfd37c95a8a29e72032abfd98312a7abe683dd
        expected=compact.txt
        set -- compact
        ;;
    *) echo "Unrecognized witness" >&2; exit 1 ;;
esac
gzip -dc "$archive" > "$tmp/tree"
digest=$(sha256 "$tmp/tree")
printf 'Raw SHA-256 %s\n' "$digest"
test "$digest" = "$raw"
"${CXX:-c++}" -O3 -std=c++17 "$here/forward.cpp" -o "$tmp/forward"
"$tmp/forward" "$tmp/tree" "$@" > "$tmp/actual.txt"
diff -u "$here/$expected" "$tmp/actual.txt"
cat "$tmp/actual.txt"
