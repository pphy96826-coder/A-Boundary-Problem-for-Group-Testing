#!/bin/sh
# Run inside the distributed directory hierarchy, or supply the directory
# containing check_budget.cpp and then the one containing check_diagonal.cpp.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
diag=$(CDPATH='' cd "${2:-"$here/.."}" && pwd)
nine=$(CDPATH='' cd "${1:-"$diag/.."}" && pwd)
if [ ! -f "$nine/check_budget.cpp" ] && [ -f "$nine/nine/check_budget.cpp" ]; then
    nine="$nine/nine"
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
build () {
    "${CXX:-c++}" -O3 -std=c++17 "$1.cpp" -o "$2"
}
python3 "$here/extract.py" "$nine/check_budget.cpp" base
build extract earlier
./earlier > earlier.rows
grep '^0 ' earlier.rows > boundary.rows
grep '^2 ' earlier.rows > width.rows
rm earlier.rows
python3 "$here/extract.py" "$diag/check_diagonal.cpp" diagonal
build extract diagonal
./diagonal > last.rows
grep '^3 ' last.rows > diagonal.rows
rm last.rows
build "$here/replay" replay
./replay boundary.rows width.rows diagonal.rows
