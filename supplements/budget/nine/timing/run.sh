#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=${1:-"$here/.."}
base=$(CDPATH='' cd "$base" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
python3 "$here/derive.py" "$base"
gzip -dc "$here/ninth.tree.gz" > witness
for name in recursive forward; do
    "${CXX:-c++}" -O3 -std=c++17 "$name.cpp" -o "$name"
done
./recursive witness 10 4 9
./forward witness 4
