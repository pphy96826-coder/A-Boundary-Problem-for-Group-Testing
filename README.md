# A boundary problem for group testing

**pphy96826-coder** · [Research paper](paper/main.pdf) · [All papers](paper/README.md) · [中文论文](paper/zh.pdf) · [中文说明](README.zh-CN.md) · [Lean proofs](lean) · [Certificates](certificates)

**Exactly 9 defectives among 27 items require 25 tests in the worst case.** Individual testing can require 26. This is the smallest failure of the Hu–Hwang–Wang conjecture. On the entire line of density one third, the exact classification for positive integers $d$ is

$$
M(3d,d)=3d-1 \quad\Longleftrightarrow\quad d\le 8.
$$

The total number $d$ of defectives among $n$ items is known, with $1\le d<n$. Each noiseless test reports whether a chosen nonempty pool contains at least one defective. Pools can depend on all previous answers. The goal is to identify every defective without error. We write $M(n,d)$ for the minimum possible worst-case number of tests, with the population size first.

## When is individual testing optimal?

Let $d_\ast(n)$ be the least positive count for which individual testing is optimal. Equivalently let $B(d)$ be the largest population with $M(n,d)=n-1$. The [boundary recurrence](lean/Arithmetic.lean) gives

$$
M(n,d)=n-1\iff d\ge d_\ast(n)\iff n\le B(d),\qquad
B(1)=3,\qquad B(d+1)=M(B(d)+2,d)+3.
$$

Each increment of $B$ is two or three. **For every $d\le15$ or $n\le46$** the [Lean proof](lean/Beyond/Fifteen.lean) establishes

$$
 M(n,d)=n-1\quad\Longleftrightarrow\quad
 \begin{cases}
 n\le3d & (n\le26),\\
 n<3d & (n\ge27).
 \end{cases}
$$

Hence $d_\ast(n)=\lceil n/3\rceil$ for $2\le n\le26$, and $d_\ast(n)=\lfloor n/3\rfloor+1$ for $27\le n\le46$. In particular $d_\ast(27)=10$. The latter expression is a **lower bound** at every $n\ge27$.

**Open question.** Does $n<3d$ always imply $M(n,d)=n-1$? A first strict failure would have at least 47 items and at least 16 defectives. The next case is governed by $M(46,15)$. The value 43 would give $d_\ast(47)=17$, while 44 would give $d_\ast(47)=16$. Saving one test on the diagonal does not settle the limiting ratio. See [equivalent criteria](supplements/single) and [a difference test](supplements/extra).

## What to check first

| Claim | Proof or computation |
|---|---|
| $M(26,8)=23$, $M(27,9)=25$ and $M(27,10)=26$ | [Lean statements and OR trees](lean/HHW.lean) and [executable certificates](certificates) |
| Smallest failure and classification of all $n=3d$ | [Complete](lean/Complete.lean) |
| $M(37,12)=35$, $M(40,13)=38$, $M(43,14)=41$ | [37](lean/Scale37.lean), [40](lean/Scale40.lean), [43](lean/Scale43.lean) and [an independent calculation](supplements/finite) |
| For all $d\ge9$, a one-test saving at $3d$ requires and admits an allowance of nine tests of size at least three per path | [Theorem](lean/Beyond/Allowance.lean) and [12,209-row lower certificate](lean/Budget/Eight.lean) |
| For $d\ge10$, pools of at most three items suffice to save a test at $3d$. Pairs and singletons alone cannot do so | [Least width](lean/Budget/TripleRange.lean) and [explicit trees](supplements/width/triples) |
| For $n>d\ge8$, $M(n,d)\le\min\{n-1,2d+\lfloor n/3\rfloor-1\}$ | [Construction](supplements/shift) and [Lean proof](lean/Beyond/Tail.lean) |
| For $n\ge3d+4$ the optimal singleton-and-pair cost equals $M(n,d)$ exactly at $n=3d+5$ with $2\le d\le7$ | [The six exceptions](lean/Beyond/Tail.lean) |
| All $M(n,8)$ through 35 items and $M(n,9)$ through 32 items | [Formulas](lean/Beyond/Flats.lean) and [independent eight-defective checks](supplements/odd) |

The [paper index](paper/README.md) separates results for unrestricted pools, resource limits and extra information about the input. A theorem taking a numerical premise proves an implication. Consult its type and the [verification guide](lean/README.md) for the status of the premise. The [budget paper](supplements/budget) distinguishes the total allowance from an allowance counting positive answers only. The [mandatory-pair model](supplements/exactpairs) requires two distinct items in every physical test.

## Reproduce the result

For the first counterexample, Python 3.10 or later with the standard library is sufficient. Run the following from the repository root.

```sh
bash verify.sh quick
shasum -a 256 -c SHA256SUMS
```

Use Lean 4.33.1 with its bundled standard library for the proofs. No raw tree or external solver is needed. Start with `(cd lean && lake build +HHW +Complete)` for the central result. A complete build includes the larger finite certificates and can take hours. Set `LEAN_NUM_THREADS=1` to reduce concurrent compilation. For the other checks, use Bash, Python 3.10 or later with assertions enabled, gzip and a C++17 compiler with 128-bit integer support. The triple lower bounds require C++20. Typesetting requires TeX Live with XeLaTeX, ctex and Fandol.

| Command | Purpose |
|---|---|
| `bash verify.sh quick` | Replay all 4,686,825 inputs of the 27-item tree and audit its matching lower certificate |
| `bash verify.sh lean` | Build the full Lean source proofs and check the axiom reports |
| `bash verify.sh replay` | Build, then replay proof terms in a fresh Lean checker |
| `bash verify.sh finite` | Verify independent lower certificates at 37, 40 and 43 items |
| `bash verify.sh check` | Run the quick check, Python audits, generator checks and supplemental computations |
| `bash verify.sh trees` | Replay the ten original decision trees in Python and C++ |
| `bash verify.sh odd` | Verify the three successive constant stretches with eight defectives |
| `bash verify.sh shift` | Check the 53 trees behind the uniform upper bound |
| `bash verify.sh budget` | Check the two strategies and finite exclusions for the large-test allowance |
| `bash verify.sh independent` | Independently replay the budget certificates and a joint path bound |
| `bash verify.sh schedule` | Verify constraints on the order and prices of large tests |
| `bash verify.sh triples` | Replay both width-three witnesses and their extensions to 30 items |
| `bash verify.sh triple-lower` | Exclude ten triples at height 26 on 29 items |
| `bash verify.sh triple-positive` | Exclude nine positive triples at the same height and width |
| `bash verify.sh papers` | Rebuild the papers and compare rendered pages when Poppler is present |

See the [finite proof guide](supplements/finite#correction-to-an-earlier-draft) for the correction of an earlier unpublished checker. The Lean proof has its own verification of every dependency.

## Earlier work and scope


[Hu, Hwang and Wang (1981)](https://doi.org/10.1137/0602011) formulated the boundary problem. [Leu (2008)](https://doi.org/10.1017/S1446181108000175) gave equivalent formulations.

The counterexample and its propagation were reported before this project was published. [NickPlaysCrypto](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/933) posted a 25-test strategy on 15 December 2026. [Spergel, v1.4.0](https://doi.org/10.5281/zenodo.25612611) gave another strategy, exact values and the extension to all $d\ge9$. Earlier small-case work includes [Yolanda101](https://github.com/Yolanda101/minimax-group-testing/blob/0529b290dde85ed7385f4d6ac3f02b4bf45c9589/paper/entropy-bound.md) and [Jung](https://doi.org/10.5281/zenodo.25531922). For asymptotic bounds below the diagonal see [Wu and Peng](https://doi.org/10.5281/zenodo.25121706).

This repository supplies a kernel-checked treatment of the upper and lower bounds, propagation, minimality and equivalent formulations, together with directly executable certificates. The drafts have not undergone journal peer review. AI assistants contributed to exploration, implementation, verification and writing.
