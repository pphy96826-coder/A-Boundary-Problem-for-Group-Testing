#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/finite.XXXXXXXX")
trap 'rm -f "$scratch/reach"; rmdir "$scratch"' EXIT
flags=(-std=c++17 -O2)
if [[ $(uname -s) == Darwin && -n ${SDKROOT:-} ]]; then
    flags+=(-isysroot "$SDKROOT")
fi
"${CXX:-c++}" "${flags[@]}" reach.cpp -o "$scratch/reach"
"${PYTHON:-python3}" -B test.py
"${PYTHON:-python3}" -B verify.py "$scratch/reach" "$@"
