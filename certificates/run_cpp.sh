#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/verify"; rmdir "$tmp"' EXIT
bash generate/build.sh independent.cpp -o "$tmp/verify"
for d in 1 2 3 4 5 6 7; do
  gzip -dc "seed/seed$d.bin.gz" | "$tmp/verify" "$((18+d))" "$d" "$((7+2*d))"
done
gzip -dc K2.bin.gz | "$tmp/verify" 26 8 21 K2
gzip -dc tree26.bin.gz | "$tmp/verify" 26 8 23
gzip -dc tree27.bin.gz | "$tmp/verify"
