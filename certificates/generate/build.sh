#!/usr/bin/env bash
set -eu
flags=()
if [[ "${OSTYPE:-}" == darwin* ]] && [[ -d /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk ]]; then
    flags+=(-isysroot /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk)
fi
exec nice -n 16 "${CXX:-c++}" -std=c++17 -O3 "${flags[@]}" "$@"
