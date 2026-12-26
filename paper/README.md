# Manuscripts

All papers are research drafts by **pphy96826-coder**.

| Document | Source | Scope |
|---|---|---|
| [English paper](main.pdf) | [main.tex](main.tex) | The counterexample, exact lower bounds, propagation, minimality and Lean verification |
| [中文论文](zh.pdf) | [zh/zh.tex](zh/zh.tex) | 中文证明、完整的 27 项树验证程序、严格版问题的等价条件 |
| [Several defective counts](../supplements/layers/layers.pdf) | [layers.tex](../supplements/layers/layers.tex) | A common decision tree, lower bounds by parity and a two-good-item criterion |
| [Finite lower bounds at 37, 40 and 43 items](../supplements/finite/README.md) | [中文说明](../supplements/finite/README.zh-CN.md) | C++ and Python proofs extending the threshold to 46 items |
| [Pool-size note](../supplements/width/width.pdf) | [width.tex](../supplements/width/width.tex) | Minimum pool size needed at the optimal height, verified with C++ |\n| [One known positive pool](../supplements/single/single.pdf) | [single.tex](../supplements/single/single.tex) | Three local conditions for the strict boundary. [Guide](../supplements/single) |
| [Exactly three good items](../supplements/threegood/threegood.pdf) | [threegood.tex](../supplements/threegood/threegood.tex) | A deletion criterion for arbitrary prior information. [Guide](../supplements/threegood) |
| [How many large tests are needed?](../supplements/budget/budget.pdf) | [budget.tex](../supplements/budget/budget.tex) | The exact formula above the budget, unit increments and a sharp allowance of nine on the diagonal. [Guide](../supplements/budget) |\n| [One large test per defective](../supplements/critical/critical.pdf) | [critical.tex](../supplements/critical/critical.tex) | The case b = d, with an exact formula and the exception at (14,2). [Guide](../supplements/critical) |\n| [Positive-pair graphs](../supplements/pairgraph/pairgraph.pdf) | [pairgraph.tex](../supplements/pairgraph/pairgraph.tex) | When the individual-testing height is necessary with prior positive pairs. [Guide](../supplements/pairgraph) |\n| [Simultaneous clique expansion](../supplements/blocks/blocks.pdf) | [blocks.tex](../supplements/blocks/blocks.tex) | An exact formula for replacing items by blocks, with a condition on a deepest path. [Guide](../supplements/blocks) |\n| [Disjoint groups](../supplements/terminal/terminal.pdf) | [terminal.tex](../supplements/terminal/terminal.tex) | One defective per group and tests of size one or two. [Guide](../supplements/terminal) |\n| [Every test has size two](../supplements/exactpairs/exactpairs.pdf) | [exactpairs.tex](../supplements/exactpairs/exactpairs.tex) | Conjecture 4.4 of Cariolaro, Shen and Zhang, graph lower bounds and strategies. [Guide](../supplements/exactpairs) |\n\n## Rebuilding the PDFs

Run `bash verify.sh papers` from the repository root for a temporary build of every manuscript. With Poppler installed this compares the rendered pages to the published PDFs. The TeX distribution, fonts and engine versions can affect pagination. For compilation alone use `VERIFY_RENDER=0 bash verify.sh papers`.\n\nWith a TeX Live installation that includes Latin Modern, XeLaTeX, ctex and Fandol, run the following from this directory.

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

The output PDFs are under `build/`. The Chinese version includes the full text of [the verifier](../certificates/short_check.py) from the repository. The English and Chinese manuscripts differ in exposition and supplementary results. Both specify the same testing model.\n