# Manuscripts

All papers are research drafts by **pphy96826-coder**.

| Document | Source | Scope |
|---|---|---|
| [English paper](main.pdf) | [main.tex](main.tex) | The counterexample, exact lower bounds, propagation, minimality and Lean verification |
| [中文论文](zh.pdf) | [zh/zh.tex](zh/zh.tex) | 中文证明、完整的 27 项树验证程序、严格版问题的等价条件 |
| [Pool-size note](../supplements/width/width.pdf) | [width.tex](../supplements/width/width.tex) | Minimum pool size needed at the optimal height, verified with C++ |

## Rebuilding the PDFs

With a TeX Live installation that includes Latin Modern, XeLaTeX, ctex and Fandol, run the following from this directory.

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build main.tex
done
(
  cd zh
  for pass in 1 2; do
    xelatex -interaction=nonstopmode -halt-on-error -output-directory=../build zh.tex
  done
)
```

The output PDFs are under `build/`. The Chinese version includes the full text of [the verifier](../certificates/short_check.py) from the repository. The English and Chinese manuscripts differ in exposition and supplementary results. Both specify the same testing model.

Consult [the additional note](../supplements/width/README.md) for its build instructions.
