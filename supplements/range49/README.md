# Why 46 items with 15 defectives require 44 tests

**pphy96826-coder** · [Paper](range49.pdf) · [TeX](range49.tex) · [中文证明](README.zh-CN.md) · [Independent replay](AUDIT46.md) · [Lean implications](Range.lean)

In adaptive noiseless OR testing with exactly $d$ defectives, let $M(n,d)$ denote the minimum worst-case number of tests for exact recovery. The two replays here prove

$$
M(46,15)>43.
$$

The pair strategy has height $\lfloor(46+3\cdot15)/2\rfloor-1=44$. This proves equality, with no restriction on pool size in the lower bound. The [previous endpoint](../../lean/Beyond/Fifteen.lean) gives $B(15)=44$, where $B(d)$ is the last population at which individual testing is optimal. The recurrence gives $B(16)=M(46,15)+3=47$, and $B(17)\ge49$.

Consequently $d_*(n)=\lfloor n/3\rfloor+1$ for $27\le n\le49$. The same calculation gives $M(47,15)=44$ and $M(47,16)=M(48,16)=46$. At 50 items the answer depends on whether $M(49,16)$ is 46 or 47. The two possible thresholds are 18 and 17, respectively.

## Verification

In this directory use Bash, Python 3.10 or later with assertions enabled and a C++17 compiler with 128-bit integers and GCC-compatible bit operations. For example, set `CXX=clang++`. Both scripts compile in temporary directories.

```sh
bash run.sh
bash run_audit46.sh
```

The first script checks the polynomial inequalities and the 810 rows of triple weights, then uses [reach.cpp](reach.cpp) to cover the initial states and [verify46.cpp](verify46.cpp) to verify all terminal obligations. The 87 entries in [early46.cert](early46.cert) only change where the two programs hand off a problem. The second script independently derives the conclusion from the unrestricted root. It does not need the early handoff file or the first replay's output.

Both read the same 164,200 rows in [proof46.cert](proof46.cert). A row lists the remaining item count, defective count and height to exclude, followed by decimal masks of pools known positive. Each row has to be proved. The SHA-256 of the file is `fe173d23faec3ca65a3d0af1e5f4a106e662bb82629951df7a32653f8d38dc21`.

| Quantity | Two-stage replay | Independent replay |
|---|---:|---:|
| First-stage state checks | 1,088,040 | 790,816 |
| Query prefixes examined in the list | 17,937,143 | 19,454,827 |
| Explicit branch checks in the list | 1,060,517 | 1,070,599 |

In the first replay all 7,459 handoff states must be covered. The two programs can stop at different points of their traversals. The [independent notes](AUDIT46.md) describe the small-instance minimax tests, malformed certificates and arithmetic checks. Both implementations check that fixing a defective decreases the remaining population and defective count by one.

## Scope of the formal proof

From the project root run `bash verify.sh supplement-lean`. The main [Lean project](../../lean) proves the threshold through 46 items unconditionally. This supplement makes the additional premise `¬ Solvable 46 15 43` explicit in [Range.lean](Range.lean). Lean checks eight deductions from it. They include the threshold through 49 items, the next dichotomy and a necessary condition on the positive answers along a single path of any strict counterexample. The two program replays supply the numerical premise.

This is an AI-assisted research draft without peer review. Prior work on the first counterexample and the diagonal is credited in the [paper](range49.pdf).
