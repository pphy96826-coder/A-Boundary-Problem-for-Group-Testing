#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
sdk=()
if [[ -d /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk ]]; then
    sdk=(-isysroot /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk)
fi
scratch=$(mktemp -d ./verify.XXXXXX)
trap 'rm -f "$scratch/reach"; rmdir "$scratch"' EXIT
"${CXX:-c++}" -std=c++17 -O2 "${sdk[@]}" reach.cpp -o "$scratch/reach"
python3 -B verify.py "$scratch/reach"
