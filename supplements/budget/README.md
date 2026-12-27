# Adaptive group testing with a budget of large pools

**pphy96826-coder** · [Paper](budget.pdf) · [Source](budget.tex) · [Height certificates](nine) · [Independent replay](nine/independent) · [Main paper](../../paper/main.pdf)

A large pool contains at least three items. Let $M_b(n,d)$ be the minimum worst-case height when each feasible path has at most $b$ large tests. A large negative test counts against this allowance. Let $B_b(d)$ be the last population at which the optimal height is $n-1$, and put $\Delta_b=3(b+1)-B_b(b+1)$.

For **all $n>d>b$** the exact formula is

$$
M_b(n,d)=\min\left\{n-1,\left\lfloor\frac{n+3d-\Delta_b}{2}\right\rfloor-1\right\}.
$$

Both $B_b(d)-B_{b+1}(d)$ and $\Delta_{b+1}-\Delta_b$ belong to $\{0,1\}$. This includes fixed counts at or below the allowance in the first assertion. The unrestricted assertion that individual testing is optimal for every $n<3d$ is equivalent to $\Delta_b\le1$ at every allowance. The general case is open in this work.

For $b<d$ and $b\le14$, [the proved cutoff](../../lean/Beyond/FifteenCost.lean) is $\Delta_b=0$ at $b\le8$ and $\Delta_b=1$ for $9\le b\le14$. Every tree beating individual testing at $n<3d$ would have a path with [at least fifteen positive large answers](../../lean/Beyond/Fifteen.lean).

## How many large pools are needed?

For every $d\ge9$ and $n\ge3d$ with even $n-d$, the least allowance to improve on the singleton-and-pair cost is **nine**. This also holds when only positive large tests are counted. In particular, at $n=3d$ a saving of one test is possible with nine large tests per path. Every strategy that saves a test has some input with at least nine positive large tests.

At $(26,8)$ and $(27,9)$, the following table concerns heights 23 and 25 respectively. The minima in each feasible row can be achieved by the same strategy.

| Maximum permitted pool size | Minimum allowance for large pools | Minimum allowance for positive large pools |
|---|---:|---:|
| 3 or less | Impossible | Impossible |
| 4 | 10 | 9 |
| 5 or more | 9 | 9 |

For width four, a [separate calculation](nine/samepath) also forces a single input with at least nine positive large tests and at least ten large tests in total.

## Reproduction and scope

- `bash verify.sh budget` from the repository root checks the two explicit strategies and the finite exclusions. `bash verify.sh independent` runs an independent replay and the single-path extension. These computations use C++17, gzip and Python 3.10 or later.
- The [three-item cap exclusion](../width) has independent C++ and [Lean proofs](../../lean/Budget/WidthThree.lean).
- The [general formula](../../lean/Budget/Formula.lean), [unit increments](../../lean/Beyond/Unit.lean) and [eight-test exclusion](../../lean/Budget/Eight.lean) give the unconditional [sharp total allowance](../../lean/Beyond/Allowance.lean). The latter certificate uses 12,209 rows of proof. See the [Chinese audit guide](../../lean/Budget/Eight.zh-CN.md).
- For all $n\ge3d$ with $n-d$ even, an allowance of $b$ large tests improves on the singleton-and-pair cost precisely if $(b\ge d,\ n\ge3d+4)$ or $(b\ge9,\ n\ge d+18)$. The Lean theorem [total_even_iff](../../lean/Beyond/EvenCost.lean) needs no numerical hypothesis. The positive-only and joint width restrictions in the same file use explicit finite premises, checked separately in C++.
- [Diagonal trees](nine/diagonal) and [simultaneous bounds](nine/samepath) are accompanied by [last-pair exclusions](nine/lastpair), [schedules](nine/schedule) and [timing-sensitive prices](nine/timing). The command `bash verify.sh schedule` runs the latter three. Raw counts and locations of nodes are properties of the supplied trees.
- To rebuild the paper, run `pdflatex -halt-on-error budget.tex` three times. For the different regime $b=d$ see [the critical budget](../critical).

## 中文摘要

每条可行路径最多允许 $b$ 次测至少三项的大池。若 $d>b$，只需知道 $b+1$ 个坏项时的逐测边界，就能算出全部最优值。额度每增加一次，逐测边界最多降低一项。$d\ge9$ 时，在 $n=3d$ 上比逐测节省一次所需的最低额度恰为 9。即使只统计大池阳性，也不能降至 8。

在 27 项中恰有 9 坏、最多测 25 次时，若每池最多四项，则大池总额度至少为 10。每池允许五项时，总额度可减至 9。两种策略都能保证每条路径至多九次大池阳性。大池总额度的下界和上界均已通过 Lean。只限制大池阳性次数的下界、四项池限制下的若干下界以及原始树统计另有程序核验。
