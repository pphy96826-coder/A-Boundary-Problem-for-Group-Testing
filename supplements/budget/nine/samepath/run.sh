#!/bin/sh
# Run with the full directory layout of the budget supplement.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
build () {
    "${CXX:-c++}" -O3 -std=c++17 "$1.cpp" -o "$2"
}
build "$here/check_path" check_path
./check_path hints.rows
grep '^0 ' hints.rows > boundary.rows
grep '^1 ' hints.rows > width.rows
grep '^2 ' hints.rows > diagonal.rows
build "$here/replay_path" replay_path
./replay_path boundary.rows width.rows diagonal.rows
python3 "$here/count.py" "$here/../independent/forward.cpp"
build counts counts
gzip -dc "$here/../combined.tree.gz" > combined.tree
./counts combined.tree 4
