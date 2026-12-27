#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 audit.cpp -o "$tmp/audit"
gzip -dc strategy.tree.gz > "$tmp/tree"
"$tmp/audit" "$tmp/tree" 20 3 16
sh independent/run.sh

gzip -dc compact.tree.gz > "$tmp/small"
"$tmp/audit" "$tmp/small" 14 3 12
sh independent/run.sh compact.tree.gz
