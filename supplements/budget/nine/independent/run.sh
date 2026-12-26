#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
src=$(CDPATH='' cd "${1:-"$here/.."}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
build () {
    "${CXX:-c++}" -O3 -std=c++17 "$1.cpp" -o "$2"
}
build "$here/forward" forward
gzip -dc "$src/strategy.tree.gz" > strategy.tree
./forward strategy.tree 5
gzip -dc "$src/combined.tree.gz" > combined.tree
./forward combined.tree 4
python3 "$here/extract.py" "$src/check_budget.cpp"
build extract extract
./extract > all.rows
grep '^0 ' all.rows > first.rows
grep '^1 ' all.rows > second.rows
grep '^2 ' all.rows > width.rows
rm all.rows
build "$here/replay" replay
./replay first.rows second.rows width.rows
