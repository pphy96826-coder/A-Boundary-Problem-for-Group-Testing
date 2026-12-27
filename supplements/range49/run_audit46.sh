#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -z "${SDKROOT:-}" && -d /Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk ]]; then
    export SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX15.sdk
fi
proof="${1:-proof46.cert}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra test_audit46.cpp -o "$tmp/regress"
"$tmp/regress"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra audit46.cpp -o "$tmp/audit"
reject() {
    printf '%s\n' "$1" >"$tmp/invalid"
    if "$tmp/audit" "$tmp/invalid" "$tmp/invalid" >"$tmp/log" 2>&1; then
        echo "Accepted an invalid certificate" >&2
        exit 1
    fi
    grep -F 'Verification failed' "$tmp/log" >/dev/null
}
# The old pin error could make the first false lower bound pass.
reject '4 1 2 15'
reject '46 15 34 7 56 448 3584 28672 229376 1835008 14680064 117440512'
reject '4 1 2 16'
reject '4 1 2 15 15'
reject '4 1 2 -18446744073709551601'
reject '4 1 2 15junk'
reject '4 1 2 0'
reject '47 15 34'
reject '3 3 0'
reject '5 1 0 3 12'
printf '%s\n' 'Ten negative certificate tests passed.'
"$tmp/audit" "$proof"
