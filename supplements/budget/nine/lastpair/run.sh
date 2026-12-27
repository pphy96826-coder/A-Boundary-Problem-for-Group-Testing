#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=${1:-"$here/.."}
base=$(CDPATH='' cd "$base" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
python3 "$here/derive.py" "$base"
for name in count replay check; do
    "${CXX:-c++}" -O3 -std=c++17 "$name.cpp" -o "$name"
done
gzip -dc "$base/combined.tree.gz" > combined.tree
./count combined.tree 4
./check proofs.rows
for stage in 0 1 2; do
    LC_ALL=C grep "^$stage " proofs.rows > "$stage.rows"
done
./replay 0.rows 1.rows 2.rows
