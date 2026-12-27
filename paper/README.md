# Manuscripts and verification notes

Research drafts by **pphy96826-coder** · [Project](../README.md) · [中文说明](../README.zh-CN.md) · [Lean guide](../lean/README.md) · [Lean 中文指南](../lean/README.zh-CN.md)

For the original question, read the main paper or its Chinese version and the [extension through 49 items](../supplements/range49/range49.pdf). A large test contains **at least three** items. A width cap limits the size of an individual test. A path allowance limits how often a kind of test or answer occurs. Some later papers also assume information beyond the number of defectives. The notation for a restricted cost is local to each paper.

## The boundary for unrestricted tests

| Paper | Source | Result |
|---|---|---|
| [A boundary problem for group testing](main.pdf) | [main.tex](main.tex) | The smallest counterexample, matching upper and lower bounds, the full $n=3d$ classification and the criterion for $n\le46$ or $d\le15$ |
| [中文主文](zh.pdf) | [zh/zh.tex](zh/zh.tex) | 27 项树的完整短验证程序、等号线的充要条件、46 项以内的精确阈值和严格区的等价问题 |
| [Individual testing through 49 items](../supplements/range49/range49.pdf) | [TeX](../supplements/range49/range49.tex) · [中文证明](../supplements/range49/README.zh-CN.md) | $M(46,15)=44$ by two program replays. [Lean](../supplements/range49/Range.lean) proves the deductions under the numerical lower bound |
| [Exact costs with disjoint positive triples](../supplements/stretch/stretch.pdf) | [TeX](../supplements/stretch/stretch.tex) · [Guide](../supplements/stretch) | Six further unrestricted values, a table of 108 exact costs and a condition on optimal openings |

The [27-item checks](../certificates) use the raw strategy and a matching lower certificate. The [37-, 40- and 43-item checks](../supplements/finite) are independent of the Lean proofs. The [weighted-terminal audit](audit_weighted.py) checks 3,852 inequalities in the 43-item proof. The [eight-defective table](../supplements/odd) gives nine consecutive exact costs.

## Unrestricted bounds and additional information

| Paper | Source | Result |
|---|---|---|
| [Disjoint triples and a path](../supplements/shift/shift.pdf) | [shift.tex](../supplements/shift/shift.tex) · [Guide](../supplements/shift/README.md) | An upper bound for all $d\ge8$. Exactly six exceptions to a saving over singletons and pairs when $n\ge3d+4$ |
| [Several defective counts](../supplements/layers/layers.pdf) | [layers.tex](../supplements/layers/layers.tex) · [Guide](../supplements/layers/README.md) | A common decision tree, bounds across layers of the same parity and a two-good-item criterion |
| [One known positive pool](../supplements/single/single.pdf) | [single.tex](../supplements/single/single.tex) · [Guide](../supplements/single/README.md) | Three local conditions detecting a change in the strict boundary |
| [Deleting shared items from positive pools](../supplements/star/star.pdf) | [star.tex](../supplements/star/star.tex) · [Guide](../supplements/star/README.md) | A partition criterion, retained positive pools and restrictions on the first queries in a hypothetical strict counterexample |
| [Upper shadows](../supplements/shadow/shadow.pdf) | [shadow.tex](../supplements/shadow/shadow.tex) · [Guide](../supplements/shadow/README.md) | An additive lower bound when a defective set contains a member of a specified family, with a five-cycle criterion |
| [Positive pools linked by a forest](../supplements/forest/forest.pdf) | [forest.tex](../supplements/forest/forest.tex) · [Guide](../supplements/forest/README.md) | Positive groups with additional positive pairs. One extra defective beyond the number of triples |
| [Positive-pair graphs](../supplements/pairgraph/pairgraph.pdf) | [pairgraph.tex](../supplements/pairgraph/pairgraph.tex) · [Guide](../supplements/pairgraph/README.md) | Clique compression and individual optimality with prior positive pairs |
| [Simultaneous clique expansion](../supplements/blocks/blocks.pdf) | [blocks.tex](../supplements/blocks/blocks.tex) · [Guide](../supplements/blocks/README.md) | An exact cost under a condition on the deepest paths |
| [Exactly three good items](../supplements/threegood/threegood.pdf) | [threegood.tex](../supplements/threegood/threegood.tex) · [Guide](../supplements/threegood/README.md) | A deletion criterion for an arbitrary prior family and restrictions on singleton openings |
| [Known good-item count](../supplements/goods/goods.pdf) | [goods.tex](../supplements/goods/goods.tex) · [Guide](../supplements/goods/README.md) | The sharp width cap for arbitrary prior families and decision problems for graphs with two good items |

## Pool sizes and path allowances

| Paper | Source | Result |
|---|---|---|
| [Minimum pool sizes](../supplements/width/width.pdf) | [width.tex](../supplements/width/width.tex) · [Guide](../supplements/width/README.md) | Why width four is needed at $(26,8)$ and $(27,9)$. Width three for all later diagonals |
| [Pools of at most three items](../supplements/sparse/sparse.pdf) | [sparse.tex](../supplements/sparse/sparse.tex) · [Guide](../supplements/sparse/README.md) | Exact costs up to eight defectives with two allowances, and at nine with no extra allowance restriction |
| [How many large tests are necessary?](../supplements/budget/budget.pdf) | [budget.tex](../supplements/budget/budget.tex) · [Guide](../supplements/budget/README.md) | An exact formula for $b<d$, unit increments, and a sharp allowance of nine on the diagonal for every $d\ge9$ |
| [One large test per defective](../supplements/critical/critical.pdf) | [critical.tex](../supplements/critical/critical.tex) · [Guide](../supplements/critical/README.md) | The critical regime $b=d$ and the exception at $(14,2)$ |
| [Critical-budget formulas](../supplements/affine/affine.pdf) | [affine.tex](../supplements/affine/affine.tex) · [Guide](../supplements/affine/README.md) | Exact heights for two and three defectives and general bounds |
| [One extra large test](../supplements/extra/extra.pdf) | [extra.tex](../supplements/extra/extra.tex) · [Guide](../supplements/extra/README.md) | Formulas at $b=d+1$. Equivalent tests of strict optimality using sparse populations and unrestricted differences |
| [Two defectives and four large tests](../supplements/four/four.pdf) | [four.tex](../supplements/four/four.tex) · [Guide](../supplements/four/README.md) | An eventual period of 5,484 |

## One defective per group

| Paper | Source | Result |
|---|---|---|
| [Independent groups with pairs](../supplements/terminal/terminal.pdf) | [terminal.tex](../supplements/terminal/terminal.tex) · [Guide](../supplements/terminal/README.md) | Disjoint groups of items, each with exactly one defective, using singletons and pairs |
| [Independent triples](../supplements/rectangles/rectangles.pdf) | [rectangles.tex](../supplements/rectangles/rectangles.tex) · [Guide](../supplements/rectangles/README.md) | Fourteen triples are the first instance where three-item tests improve on pairs |
| [Independent groups of five](../supplements/quinary/quinary.pdf) | [quinary.tex](../supplements/quinary/quinary.tex) · [Guide](../supplements/quinary/README.md) | Seven tests for three groups of five and sharp bounds with additional groups of four |

## Exactly two distinct original items in every test

| Paper | Source | Result |
|---|---|---|
| [Adaptive pair testing](../supplements/exactpairs/exactpairs.pdf) | [exactpairs.tex](../supplements/exactpairs/exactpairs.tex) · [Guide](../supplements/exactpairs/README.md) | The range of Conjecture 4.4 of Cariolaro, Shen and Zhang, graph bounds and grouping strategies |
| [Two graph bounds](../supplements/exactpairs/extended/transition.pdf) | [transition.tex](../supplements/exactpairs/extended/transition.tex) · [Guide](../supplements/exactpairs/extended/README.md) | Sharp criteria for equality and exact values through 238 items with at least two good items. The full range has a paper proof |
| [A linear gap](../supplements/exactpairs/lineargap/lineargap.pdf) | [lineargap.tex](../supplements/exactpairs/lineargap/lineargap.tex) · [Guide](../supplements/exactpairs/lineargap/README.md) | A family with a linear difference between the optimum and the larger of two graph bounds |

## How to interpret the proofs

The main threshold through 46 items and the unrestricted $n=3d$ results have unconditional Lean proofs. The extension through 49 uses the stated external numerical bound. Run `bash verify.sh supplement-lean` for the additional Lean statements. The [width classification](../lean/Beyond/FullWidth.lean) and [total allowance](../lean/Beyond/Allowance.lean) also have unconditional Lean proofs. Other sections use explicit finite hypotheses, hand proofs or standalone computations. For example, [ten total triples](../supplements/width/triples/lower) and [nine positive triples](../supplements/width/triples/positive) are excluded at height 26 on $(29,9)$ by separate C++20 calculations. Counts of individual nodes in a raw strategy are checked on that serialized tree. A Lean existence proof may instead reuse a previously certified subtree.

These drafts have not been peer reviewed. AI assistants contributed to research, implementation, verification and writing. Earlier reports of the counterexample and its propagation are credited in the main paper and the [project history](../README.md#earlier-work-and-scope).

## Rebuilding the PDFs

Run `bash verify.sh papers` from the repository root for a temporary build of every manuscript. With Poppler installed this compares the rendered pages to the published PDFs. The TeX distribution, fonts and engine versions can affect pagination. For compilation alone use `VERIFY_RENDER=0 bash verify.sh papers`.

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
