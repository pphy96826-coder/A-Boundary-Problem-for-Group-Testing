#!/usr/bin/env bash
# Generate all data in a fresh directory. The flat file checks stand on their own.
set -euo pipefail
cd "$(dirname "$0")"
base=$(cd .. && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
bash build.sh witness.cpp -o "$tmp/witness"
cd "$tmp"
for d in 1 2 3 4 5 6 7; do
  ./witness "$((18+d))" "$d" "$((7+2*d))" small.bin
  gzip -dc "$base/seed/seed$d.bin.gz" | cmp small.bin -
done
./witness 26 8 21 K2.raw 7 56
python3 "$base/assemble.py" K2.raw
for f in K2.bin.gz tree26.bin.gz tree27.bin.gz; do
  gzip -dc "$base/$f" > original.bin
  gzip -dc "$f" | cmp original.bin -
  printf '%s agrees after decompression.\n' "$f"
done
