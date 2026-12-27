#!/usr/bin/env bash
# Run from any directory. No network access is needed once Lean is installed.
set -euo pipefail
cd "$(dirname "$0")"
quick() {
  python3 -B certificates/short_check.py
  python3 -B certificates/audit_lower.py
}
auxiliary() {
  (cd lean && python3 -B boundary_audit.py && python3 -B longer_audit.py && python3 -B tools/compare.py && python3 -B budget_eight_audit.py && python3 -B width_three_audit.py)
  python3 -B paper/audit_weighted.py
  python3 -B supplements/layers/check_example.py
  python3 -B supplements/exactpairs/check.py
  python3 -B supplements/terminal/check_terminal.py
  python3 -B supplements/four/check.py
  (cd supplements/width/even && python3 -B check.py)
  (cd supplements/forest && python3 -B verify_forest.py)
  python3 -B supplements/affine/check_affine.py
  python3 -B supplements/exactpairs/extended/check.py
  python3 -B supplements/exactpairs/lineargap/check.py
  (cd supplements/rectangles && python3 -B lower.py && python3 -B table.py && python3 -B upper.py)
  python3 -B supplements/quinary/check.py
  (cd supplements/sparse && python3 -B check.py --through 8 && python3 -B verify_nine.py)
}
range49() {
  bash supplements/range49/run.sh
  bash supplements/range49/run_audit46.sh
}
supplement_lean() (
  local script="$PWD/supplements/check_lean.sh"
  cd lean
  lake build +Beyond.FifteenCost +Beyond.Flats +Budget.WidthSparseCore +Odd8 +Odd9 +Lower.Rename
  lake env bash "$script"
)
proofs() {
  (cd lean && lake build +Research +Audit)
}
trees() {
  (cd certificates && python3 -B run_checks.py && bash run_cpp.sh)
}
schedules() {
  sh supplements/budget/nine/lastpair/run.sh
  sh supplements/budget/nine/schedule/run.sh
  sh supplements/budget/nine/timing/run.sh
}
odd_layers() {
  bash supplements/odd/first/run.sh
  bash supplements/odd/second/run.sh
}
triple_lower() (
  scratch=$(mktemp -d)
  trap 'if test -f "$scratch/lower"; then unlink "$scratch/lower"; fi; rmdir "$scratch"' EXIT
  "${CXX:-c++}" -O3 -std=c++20 supplements/width/triples/lower/triple_count.cpp -o "$scratch/lower"
  "$scratch/lower"
)
triple_positive() (
  scratch=$(mktemp -d)
  trap 'if test -f "$scratch/positive"; then unlink "$scratch/positive"; fi; rmdir "$scratch"' EXIT
  "${CXX:-c++}" -O3 -std=c++20 supplements/width/triples/positive/path_lower.cpp -o "$scratch/positive"
  "$scratch/positive"
)
shift_trees() (
  scratch=$(mktemp -d)
  trap 'if test -f "$scratch/decoder"; then unlink "$scratch/decoder"; fi; rmdir "$scratch"' EXIT
  "${CXX:-c++}" -O3 -std=c++17 supplements/shift/verify_shift.cpp -o "$scratch/decoder"
  python3 -B -c 'import lzma,shutil,sys
with lzma.open("supplements/shift/shift.xz") as f:
    shutil.copyfileobj(f,sys.stdout.buffer)' | "$scratch/decoder"
)
case "${1:-quick}" in
  quick) quick ;;
  range49) range49 ;;
  stretch) bash supplements/stretch/run.sh ;;
  supplement-lean) supplement_lean ;;
  check) quick; auxiliary ;;
  finite) shift; bash supplements/finite/run.sh "$@" ;;
  budget) bash supplements/budget/nine/run.sh ;;
  independent) sh supplements/budget/nine/independent/run.sh
               sh supplements/budget/nine/diagonal/independent/run.sh
               sh supplements/budget/nine/samepath/run.sh ;;
  schedule) schedules ;;
  odd) odd_layers ;;
  triple-lower) triple_lower ;;
  triple-positive) triple_positive ;;
  shift) shift_trees ;;
  papers) bash paper/rebuild.sh ;;
  trees) trees ;;
  triples) sh supplements/width/triples/run.sh ;;
  lean) proofs ;;
  replay) proofs; (cd lean && lake env leanchecker --fresh -v Research) ;;
  all) quick; auxiliary; bash supplements/finite/run.sh; trees
       range49; bash supplements/stretch/run.sh
       sh supplements/width/triples/run.sh
       bash supplements/budget/nine/run.sh
       sh supplements/budget/nine/independent/run.sh
       sh supplements/budget/nine/diagonal/independent/run.sh
       sh supplements/budget/nine/samepath/run.sh
       schedules; odd_layers; triple_lower; triple_positive; shift_trees
       proofs; supplement_lean ;;
  *) printf 'Usage: bash verify.sh [quick|check|finite|range49|stretch|supplement-lean|odd|triples|triple-lower|triple-positive|shift|schedule|budget|independent|papers|trees|lean|replay|all]\n' >&2; exit 2 ;;
esac
