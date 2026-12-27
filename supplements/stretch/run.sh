#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
scratch=$(mktemp -d ./proof.XXXXXXXX)
trap 'rm -f "$scratch/reach"; rmdir "$scratch"' EXIT
flags=(-std=c++17 -O2)
if [[ $(uname -s) == Darwin ]]; then
    # Some older linkers cannot read the newest installed SDK.
    sdk=${SDKROOT:-$(xcrun --sdk macosx15.4 --show-sdk-path 2>/dev/null || true)}
    if [[ -n $sdk ]]; then
        flags+=(-isysroot "$sdk")
    fi
fi
"${CXX:-c++}" "${flags[@]}" reach.cpp -o "$scratch/reach"
"${PYTHON:-python3}" -B check.py "$scratch/reach"
