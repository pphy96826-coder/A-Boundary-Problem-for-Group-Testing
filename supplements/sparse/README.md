# Adaptive group testing with pools of at most three items

**pphy96826-coder**

[Paper](sparse.pdf) · [LaTeX source](sparse.tex) · [Lean proof](../../lean/Budget/WidthSparse.lean) · [Nine-defective proof](../../lean/Budget/WidthSparseNine.lean)

This research draft has not undergone peer review. AI assistants contributed to the mathematical arguments, software, formal proofs and writing.

## Scope

There are exactly $d$ defectives among $n$ items, with $1\le d<n$. A noiseless adaptive test asks whether its pool contains a defective. Every pool has size at most three. On any path allow at most $b$ triples, including at most $z$ that return a positive answer. Set

$$
 A=\min\{n-1,\lfloor(n+3d)/2\rfloor-1\},\quad
 F=2d+\lfloor(n-2)/3\rfloor,\quad H_b=\lfloor(n+4d-b-3)/2\rfloor .
$$

A strategy of height $A$ always exists. When $b,z\ge d$, a strategy of height $\min\{A,\max(F,H_b)\}$ exists. These claims are constructive for every $d$. In particular, $d$ triples and $3d$ tests suffice for $3d+4$ items.

For $1\le d\le7$ the two cases $\min(b,z)<d$ and $\min(b,z)\ge d$ give the exact costs $A$ and $\min\{A,\max(F,H_b)\}$ respectively. The same conclusion at $d=8$ and the formula $M_3(n,9)=\min\{n-1,17+\lfloor n/3\rfloor\}$ use the [26-item width-three exclusion](../width/README.md). The [22,107-row Lean certificate](../../lean/Budget/WidthThree.lean) proves this exclusion. The [unconditional statements](../../lean/Beyond/FullWidth.lean) are `joint_eight`, `first_eight`, `best_eight`, `ninth` and `ninth_prefix` in `HHW.Budget.WidthSparse`.

For every $r\ge0$, the construction at $(29+3r,9)$ takes at most $26+r$ tests, $14+r$ triples and 12 positive triples. Under the 26-item exclusion each of the first $r$ negative answers at this height must be to a triple. With the [additional exclusion at 29 items](../width/triples/lower/README.md) the minimum total allowance is between $11+r$ and $14+r$. A [second C++20 calculation](../width/triples/positive) forces at least ten positive triples on some path. The precise minima within these bounds remain open here.

## Independent audits

Use Python 3.10 or later and its standard library. From this directory run

```sh
python3 -B check.py --through 8
python3 -B verify_nine.py
```

The first script runs a deterministic decoder whose only access to the defective set is by OR answers. For each input the caller checks the decoded set, pool sizes and both allowances. The full run includes all 3,677,204 inputs on the eight populations $(3d+4,d)$, 81,440 input and allowance combinations at $2\le n\le11$, and 2,000 seeded examples at larger sizes. The default omits the two largest anchors. To check a single instance exhaustively, use for example `python3 -B check.py --case 23 4 5 4`.

The second script reads [nine.xz](nine.xz). For $k=7,8$ in that order, the first $3k$ labels on 29 items form $k$ consecutive triples known to be positive. Each continuation is stored as 32-bit unsigned little-endian query masks in preorder, negative subtree first, with zero for a leaf. Bit 0 denotes the first item. All valid nine-subsets are generated independently. The checker tests all branches and rejects an ambiguous leaf or a trailing node.

```text
k=7 inputs=234738 maxima=(19, 7, 5)
k=8 inputs=85293 maxima=(18, 2, 2)
verified 320031 conditional inputs
```

The maxima are height, total triples and positive triples in the continuation. For $k=0,\ldots,6$ follow the first $k$ positive answers in [the compact tree](../width/triples/compact.tree.gz). From the repository root run `bash verify.sh triples` to verify that tree and `bash verify.sh triple-lower` for the additional ten-triple exclusion.

## Lean verification

From the repository root with the pinned Lean toolchain run

```sh
cd lean
lake build +Budget.WidthSparseCost +Beyond.FullWidth
lake env leanchecker -v Budget.WidthSparseCore Budget.WidthSparsePath Budget.WidthSparseUpper Budget.WidthSparse Budget.WidthSparseLift Budget.WidthSparseChunk00 Budget.WidthSparseChunk01 Budget.WidthSparseChunk02 Budget.WidthSparseChunk03 Budget.WidthSparseChunk04 Budget.WidthSparseChunk05 Budget.WidthSparseCertificates Budget.WidthSparseNine Budget.WidthSparseCost
```

In the namespace `HHW.Budget.WidthSparse`, `joint_bound` proves the construction, `joint_seven` proves the first seven exact cases, and `joint_iff` states the extension through eight. The declarations `first_saving` and `optimal_charge` give the least allowances. Theorems `nine_upper` and `nine_iff` treat arbitrary population sizes at nine defectives. Theorems `forced_prefix` and `eleven_of_checks` transfer the finite exclusions to larger populations.

The generator is optional. From the repository root reproduce the seven generated files in a temporary directory and compare them byte for byte.

```sh
set -eu
out=$(mktemp -d)
python3 -B supplements/sparse/generate_nine.py --lean lean --output "$out"
for f in "$out"/*.lean; do cmp "$f" "lean/Budget/$(basename "$f")"; done
```

Each generated proof term is checked in Lean. The generator, tree search and Python audits are outside the logical premises of the upper bounds.

## Typesetting

Run `pdflatex -interaction=nonstopmode -halt-on-error sparse.tex` twice from this directory with TeX Live, including TikZ. The source suppresses time-dependent PDF metadata.
