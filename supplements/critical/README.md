# One large test per defective in adaptive group testing

**pphy96826-coder** · [Paper](critical.pdf) · [Source](critical.tex) · [Lean entry](../../lean/Budget/Equal.lean) · [General budget](../budget)

The number $d$ of defectives is known. Every feasible path can contain at most $d$ tests on three or more items. A pool is charged once regardless of which items it meets or how the test turns out.

Let $B_b(j)$ be the last population with $j$ defectives where individual testing is optimal at allowance $b$. Write $G_d=\sum_{j=1}^d (3j-B_{j-1}(j))$. Whenever $n+G_d\ge 2d^2+2d+3$ and $d\ge1$,

$$
M_d(n,d)=\left\lceil\frac{d(n+3d+1)-G_d}{2(d+1)}\right\rceil .
$$

The sufficient threshold is uniform. It can overestimate the threshold for a particular $d$. At $(14,2)$ the formula gives seven and the actual value is eight, so reducing the additive constant by one uniformly fails.

In [Lean](../../lean), run `lake build +Budget.Equal`. The statements `critical_tree_iff` and `marked_iff` cover the unrestricted input family and the version with disjoint prior positive pools. The bound `projected_lower` has a weaker size requirement. The sharpness example is in [Exception.lean](../../lean/Budget/Exception.lean). To rebuild the paper run `pdflatex -halt-on-error critical.tex` three times.

## 中文摘要

当每条路径至多允许 $d$ 次大池混检，且恰有 $d$ 个坏样本时，最优次数在上述范围内满足精确公式。$G_d$ 只需要有限个至多 $3d$ 项的边界。特别地，两个坏样本且 $n\ge15$ 时恰需 $\lceil(n+7)/3\rceil$ 次，$n=14$ 时恰需 8 次。公式、例外及附带不交阳性池的结果均已通过 Lean。
