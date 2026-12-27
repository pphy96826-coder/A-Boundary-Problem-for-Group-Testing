#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sdk=()
if [[ -d /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk ]]; then
    sdk=(-isysroot /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk)
fi
scratch=$(mktemp -d ./verify.XXXXXX)
trap 'rm -f "$scratch/reach" "$scratch/check"; rmdir "$scratch"' EXIT
"${CXX:-c++}" -std=c++17 -O2 "${sdk[@]}" reach.cpp -o "$scratch/reach"
python3 -B verify.py "$scratch/reach"
"${CXX:-c++}" -std=c++17 -O2 "${sdk[@]}" check.cpp -o "$scratch/check"
gzip -dc M32.tree.gz | "$scratch/check"
printf 'M(30,8) >= 25, M(32,8) <= 25. Hence M(30,8) = M(31,8) = M(32,8) = 25.\n'
printf "The six fresh triple prefix and M(33,8) >= 26 are verified. See README.md for M(33..35,8)=26.\n"
