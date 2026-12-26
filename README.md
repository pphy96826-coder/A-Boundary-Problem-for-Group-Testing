# A boundary problem for group testing

**pphy96826-coder** · [Research paper](paper/main.pdf) · [中文论文](paper/zh.pdf) · [中文说明](README.zh-CN.md) · [Lean proofs](lean) · [Certificates](certificates)

**Exactly 9 defectives among 27 items require 25 tests in the worst case.** Individual testing can require 26. This is the smallest failure of the Hu–Hwang–Wang conjecture. On the entire line of density one third, the exact classification for positive integers $d$ is

$$
M(3d,d)=3d-1 \quad\Longleftrightarrow\quad d\le 8.
$$

The total number $d$ of defectives among $n$ items is known, with $1\le d<n$. Each noiseless test reports whether a chosen nonempty pool contains at least one defective. Pools can depend on all previous answers. The goal is to identify every defective without error. We write $M(n,d)$ for the minimum possible worst-case number of tests, with the population size first.

## What is verified

| Result | Where to check |
|---|---|
| $M(26,8)=23$, $M(27,9)=25$ and $M(27,10)=26$ | [Exact values and Boolean OR trees](lean/HHW.lean) |
| $M(3d,d)\le 3d-2$ for every $d\ge9$ | [Constructive proof](lean/CoreProof.lean) |
| First failure at $(27,9)$ and the full diagonal classification | [Classification](lean/Complete.lean) |
| Concrete counterexamples to Leu’s three equivalent formulations | [Split and shifted cases](lean/Complete.lean) · [Triple families](lean/Triple.lean) |
| Exact recurrence for the last optimal population $B(d)$ | [Arithmetic](lean/Arithmetic.lean) · [Optimal affine bounds](lean/Profile.lean) |
| Individual-testing threshold for every $2\le n\le37$ | [Extended table](lean/Further.lean) |

Let $d_\ast(n)$ be the smallest positive number of defectives for which individual testing is optimal. The Lean proof gives $d_\ast(n)=\lceil n/3\rceil$ for $2\le n\le26$, and $d_\ast(n)=\lfloor n/3\rfloor+1$ for $27\le n\le37$. In particular $d_\ast(27)=10$. The latest Lean certificate proves $M(34,11)=32$ and gives $B(12)=35$.

For every $n\ge27$ the latter expression is a **lower bound**. Whether equality holds throughout this range is a separate question. The theorem `HHW.strict_classification_iff` reduces it to proving $M(3t-2,t-1)>3t-5$ for infinitely many integers $t$. A saving of one test at the boundary also leaves the asymptotic threshold ratio undecided.

The [shifted-diagonal theorem](lean/Leu.lean) further gives $M(3d+2,d)=3d$ exactly for $1\le d\le7$. It characterizes a two-item increase in $B(d)$ by the costs of two families with information on a specified triple.

## Further results

A separate [C++ and Python certificate](supplements/finite) gives $M(37,12)=35$, hence $B(13)=38$ and the threshold formula through **40 items**. This computation is separate from the Lean proof through 37 items. The guide documents a correction to an earlier, unpublished checker and regression tests for the corrected rule.

[One adaptive group-testing tree for several defective counts](supplements/layers/layers.pdf) proves that at $d<n$ the exact-count height also suffices when the count is in $\{d,d-2,d-4,\dots\}$. It permits arbitrary upward-closed prior information. The [sources](supplements/layers) include a graph example, a two-good-item criterion and links to the Lean theorems.

## Minimum pool size

This supplement uses separate C++ checkers. The Lean results above stand on their own.

[Pool size and optimality](supplements/width/width.pdf) · [Programs and tree](supplements/width). For both (26,8) and (27,9), a cap of three items per test costs one additional test. An optimal strategy can have just one four-item node in the entire tree and no larger tests.

## Reproduce the result

From the repository root with Python 3.10 or later and no third-party packages, run

```sh
python3 certificates/short_check.py
python3 certificates/audit_lower.py
```

The first command checks a fixed decision tree on **all 4,686,825 inputs**. The second checks a lower-bound proof covering every possible first query by symmetry and containment. No search is needed. The [certificate guide](certificates/README.md) describes the binary format, the additional small cases and the C++ checks.

With Lean 4.33.1 and its bundled standard library, run

```sh
cd lean
lake build +Research +Audit
```

This checks the table above from Lean source. All numerical proof steps use kernel reduction. The reported dependencies of the main theorems are just `propext`, `Classical.choice` and `Quot.sound`. The [Lean guide](lean/README.md) gives shorter entry points, the model equivalence, and instructions for replaying the compiled proof terms.

From the root, `bash verify.sh check` adds a second lower-bound audit and regenerates 16 of the proof files in a temporary directory. Run `bash verify.sh finite` for the separate 37-item lower bound. Use `bash verify.sh trees` for all ten raw trees with Python and C++17. Run `bash verify.sh replay` for a Lean build followed by fresh kernel replay.

## Earlier work and scope

[Hu, Hwang and Wang (1981)](https://doi.org/10.1137/0602011) formulated the boundary problem. [Leu (2008)](https://doi.org/10.1017/S1446181108000175) gave equivalent formulations.

The counterexample and its propagation were reported before this project was published. [NickPlaysCrypto](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/933) posted a 25-test strategy on 15 December 2026. [Spergel, v1.4.0](https://doi.org/10.5281/zenodo.25612611) gave another strategy, exact values and the extension to all $d\ge9$. Earlier small-case work includes [Yolanda101](https://github.com/Yolanda101/minimax-group-testing/blob/0529b290dde85ed7385f4d6ac3f02b4bf45c9589/paper/entropy-bound.md) and [Jung](https://doi.org/10.5281/zenodo.25531922). For asymptotic bounds below the diagonal see [Wu and Peng](https://doi.org/10.5281/zenodo.25121706).

This repository supplies a kernel-checked treatment of the upper and lower bounds, propagation, minimality and equivalent formulations, together with directly executable certificates. The drafts have not undergone journal peer review. AI assistants contributed to exploration, implementation, verification and writing.
