#!/usr/bin/env bash
# Rebuild from source in a temporary directory. Compare rendered pages
# when Poppler is installed. Set VERIFY_RENDER=0 to omit that option.
set -euo pipefail
cd "$(dirname "$0")"
scratch=$(mktemp -d "${TMPDIR:-/tmp}/group-testing-papers.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
export SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1
check_render() {
  local published="$1" rebuilt="$2"
  if [[ "${VERIFY_RENDER:-1}" == 1 ]] && command -v pdftoppm >/dev/null; then
    python3 - "$published" "$rebuilt" <<'PY'
from hashlib import sha256
from subprocess import Popen, PIPE
from sys import argv

def digest(path):
    h = sha256()
    with Popen(["pdftoppm", "-scale-to", "1200", path], stdout=PIPE) as p:
        for block in iter(lambda: p.stdout.read(1 << 20), b""):
            h.update(block)
    if p.returncode:
        raise SystemExit("Rendering failed for " + path)
    return h.hexdigest()

if digest(argv[1]) != digest(argv[2]):
    raise SystemExit("Rendered pages differ for " + argv[1] +
                     ". Check TeX fonts and versions. Set VERIFY_RENDER=0 for a source build alone.")
print("Rendered pages match", argv[1])
PY
  fi
}
build_paper() (
  local source="$1" document="$2" engine="$3" reference="$4" out="$scratch/$2"
  mkdir -p "$out"
  cd "$source"
  for pass in 1 2 3; do
    "$engine" -interaction=nonstopmode -halt-on-error -output-directory="$out" "$document.tex" >"$out/build.log" || {
      tail -n 30 "$out/build.log"
      exit 1
    }
  done
  if grep -E 'Overfull|Missing character|undefined references|undefined citations' "$out/build.log"; then
    exit 1
  fi
  echo "Rebuilt $document.pdf"
  check_render "$reference" "$out/$document.pdf"
)
build_paper . main pdflatex main.pdf
build_paper zh zh xelatex ../zh.pdf
for document in ../supplements/*/*.tex ../supplements/exactpairs/*/*.tex; do
  stem=$(basename "$document" .tex)
  build_paper "$(dirname "$document")" "$stem" pdflatex "$stem.pdf"
done
