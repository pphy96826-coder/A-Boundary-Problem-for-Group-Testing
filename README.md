# A boundary problem for group testing

**pphy96826-coder** · [Research paper](paper/main.pdf) · [All papers](paper/README.md) · [中文论文](paper/zh.pdf) · [中文说明](README.zh-CN.md) · [Lean proofs](lean) · [Certificates](certificates)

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
| Individual-testing threshold for every $2\le n\le40$ | [Extended table](lean/Beyond/Thirteen.lean) |

Let $d_\ast(n)$ be the smallest positive number of defectives for which individual testing is optimal. The Lean proof gives $d_\ast(n)=\lceil n/3\rceil$ for $2\le n\le26$, and $d_\ast(n)=\lfloor n/3\rfloor+1$ for $27\le n\le40$. In particular $d_\ast(27)=10$. The [37-item Lean certificate](lean/Scale37.lean) proves $M(37,12)=35$ and gives $B(13)=38$.

A separate [two-stage computation](supplements/finite) proves $M(40,13)=38$ and $M(43,14)=41$, hence $B(14)=41$ and $B(15)=44$. It extends the exact criterion to **all $n\le46$ or $d\le15$**. Within that range, for $1\le d<n$,

$$
M(n,d)=n-1\quad\Longleftrightarrow\quad
\begin{cases}
n\le3d & n\le26,\\
n<3d & n\ge27.
\end{cases}
$$

For every $n\ge27$ the latter expression is a **lower bound**. Whether equality holds throughout this range is a separate question. The theorem `HHW.strict_classification_iff` reduces it to proving $M(3t-2,t-1)>3t-5$ for infinitely many integers $t$. The [one-pool paper](supplements/single) gives equivalent conditions involving three families of positive pools. A saving of one test at the boundary also leaves the asymptotic threshold ratio undecided.

The [shifted-diagonal theorem](lean/Leu.lean) further gives $M(3d+2,d)=3d$ exactly for $1\le d\le7$. It characterizes a two-item increase in $B(d)$ by the costs of two families with information on a specified triple.

## How many large tests are necessary?

Call a test large if the pool has at least three items. For every $d\ge9$ the **least** allowance of large tests per path that permits a saving at $n=3d$ is **nine**. This remains true if only positive large tests count. For the optimal height of 25 at $(27,9)$ the least allowance is ten if every pool is capped at four items. See [the theorem and proof](supplements/budget/budget.pdf), [Lean upper bounds](lean/Budget/CapGrowth.lean) and [independently replayable finite lower checks](supplements/budget/nine).

The [general formula](lean/Budget/Formula.lean) determines the exact height at all $n>d>b$ from one boundary at $d=b+1$, when at most $b$ large tests are allowed. A separate [critical-budget formula](supplements/critical) applies for $b=d$. For the unrestricted problem, any saving with $n<3d$ would force at least $2d$ positives, $d$ positive nonsingletons and thirteen positive large tests [on a single input](lean/Beyond/Thirteen.lean).

## Further results

The [paper index](paper/README.md) links the proofs and source files. Topics include a [common decision tree for multiple counts](supplements/layers), [positive-pair graphs](supplements/pairgraph), [three good items](supplements/threegood), [clique expansion](supplements/blocks), [disjoint groups](supplements/terminal) and [the smallest usable pool-size cap](supplements/width).

A different model requires every test to contain exactly two distinct original items. The [fixed-pair paper](supplements/exactpairs) determines the answer on the entire domain of [Conjecture 4.4 of Cariolaro, Shen and Zhang](https://arxiv.org/pdf/1407.3631#page=6). Its smallest counterexample is $(11,4)$, where the optimum is ten and the proposed value is eleven.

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

### Additional checks from the repository root

| Command | What is checked |
|---|---|
| `bash verify.sh check` | Python audits, regeneration of 16 proof files and the small checks in the supplements |
| `bash verify.sh finite` | The C++17 and Python lower certificates for 37, 40 and 43 items |
| `bash verify.sh budget` | The two upper trees and finite lower checks for the large-test allowance |
| `bash verify.sh independent` | The independent budget replay and the single-path extension |
| `bash verify.sh trees` | Ten raw trees, with Python and C++17 |
| `bash verify.sh replay` | The full Lean build and fresh replay of the compiled research proofs |
| `bash verify.sh papers` | Rebuild all PDFs with TeX Live and compare the pages if Poppler is available |

See the [finite proof guide](supplements/finite#correction-to-an-earlier-draft) for the correction of an earlier, unpublished checker. The Lean source build uses neither that checker nor the corrected C++ and Python computations.

## Earlier work and scope

[Hu, Hwang and Wang (1981)](https://doi.org/10.1137/0602011) formulated the boundary problem. [Leu (2008)](https://doi.org/10.1017/S1446181108000175) gave equivalent formulations.

The counterexample and its propagation were reported before this project was published. [NickPlaysCrypto](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/933) posted a 25-test strategy on 15 December 2026. [Spergel, v1.4.0](https://doi.org/10.5281/zenodo.25612611) gave another strategy, exact values and the extension to all $d\ge9$. Earlier small-case work includes [Yolanda101](https://github.com/Yolanda101/minimax-group-testing/blob/0529b290dde85ed7385f4d6ac3f02b4bf45c9589/paper/entropy-bound.md) and [Jung](https://doi.org/10.5281/zenodo.25531922). For asymptotic bounds below the diagonal see [Wu and Peng](https://doi.org/10.5281/zenodo.25121706).

This repository supplies a kernel-checked treatment of the upper and lower bounds, propagation, minimality and equivalent formulations, together with directly executable certificates. The drafts have not undergone journal peer review. AI assistants contributed to exploration, implementation, verification and writing.
