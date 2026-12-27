#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d "${TMPDIR:-/tmp}/m46.XXXXXXXX")"
trap 'rm -rf "$tmp"' EXIT
if [ -z "${SDKROOT:-}" ] && [ -d /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk ]; then
    export SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk
fi
"${PYTHON:-python3}" -B check.py
"${PYTHON:-python3}" -B coefficients.py
"${CXX:-c++}" -std=c++17 -O3 reach.cpp -o "$tmp/reach"
"${CXX:-c++}" -std=c++17 -O3 verify46.cpp -o "$tmp/verify46"
"$tmp/reach" 46 15 43 early46.cert >"$tmp/targets"
"$tmp/verify46" proof46.cert <"$tmp/targets"
