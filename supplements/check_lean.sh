#!/usr/bin/env bash
# Run from lean with "lake env bash ../supplements/check_lean.sh"
# after building +Beyond.FifteenCost +Beyond.Flats +Budget.WidthSparseCore.
set -euo pipefail
sup=$(cd "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
lean "$sup/range49/Range.lean"
for name in Stretch Opening; do
  lean "$sup/stretch/$name.lean"
done
lean -R "$sup/stretch" -o "$scratch/StretchCore.olean" "$sup/stretch/StretchCore.lean"
export LEAN_PATH="$scratch:$LEAN_PATH"
lean "$sup/stretch/StretchPrior.lean"
lean "$sup/stretch/StretchLabels.lean"
