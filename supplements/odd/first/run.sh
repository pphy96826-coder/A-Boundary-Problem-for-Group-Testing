#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sdk=()
if [[ -d /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk ]]; then
    sdk=(-isysroot /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk)
fi
scratch=$(mktemp -d ./verify.XXXXXX)
trap 'rm -f "$scratch/check"; rmdir "$scratch"' EXIT
"${CXX:-c++}" -std=c++17 -O2 "${sdk[@]}" check.cpp -o "$scratch/check"
gzip -dc M29.tree.gz | "$scratch/check"
bash lower27/run.sh
printf 'M(27,8) >= 24, M(29,8) <= 24. Hence M(27,8) = M(28,8) = M(29,8) = 24.\n'
