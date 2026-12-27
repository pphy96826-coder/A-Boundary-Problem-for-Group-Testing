#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/group-testing-budget.XXXXXXXX")
trap 'rm -f "$tmp/check_budget" "$tmp/audit" "$tmp/tree" "$tmp/check_diagonal"; rmdir "$tmp"' EXIT
flags=(-std=c++17 -O3 -Wall -Wextra -Werror)
"${CXX:-c++}" "${flags[@]}" audit.cpp -o "$tmp/audit"
gzip -dc strategy.tree.gz > "$tmp/tree"
"$tmp/audit" "$tmp/tree" 9 5 9
gzip -dc combined.tree.gz > "$tmp/tree"
"$tmp/audit" "$tmp/tree" 10 4 9
"${CXX:-c++}" "${flags[@]}" check_budget.cpp -o "$tmp/check_budget"
"$tmp/check_budget"
"${CXX:-c++}" "${flags[@]}" diagonal/check_diagonal.cpp -o "$tmp/check_diagonal"
"$tmp/check_diagonal"
