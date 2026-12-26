#!/usr/bin/env bash
# Run from any directory. No network access is needed once Lean is installed.
set -euo pipefail
cd "$(dirname "$0")"
quick() {
  python3 -B certificates/short_check.py
  python3 -B certificates/audit_lower.py
}
auxiliary() {
  (cd lean && python3 -B boundary_audit.py && python3 -B longer_audit.py && python3 -B tools/compare.py)
  python3 -B supplements/layers/check_example.py
}
proofs() {
  (cd lean && lake build +Research +Audit)
}
trees() {
  (cd certificates && python3 -B run_checks.py && bash run_cpp.sh)
}
case "${1:-quick}" in
  quick) quick ;;
  check) quick; auxiliary ;;
  finite) bash supplements/finite/run.sh ;;
  trees) trees ;;
  lean) proofs ;;
  replay) proofs; (cd lean && lake env leanchecker --fresh -v Research) ;;
  all) quick; auxiliary; bash supplements/finite/run.sh; trees; proofs ;;
  *) printf 'Usage: bash verify.sh [quick|check|finite|trees|lean|replay|all]\n' >&2; exit 2 ;;
esac
