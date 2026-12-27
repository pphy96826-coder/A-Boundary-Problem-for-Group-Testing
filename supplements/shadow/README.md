# An additive bound for upper shadows and an exact five-cycle criterion

**pphy96826-coder** · [Paper](shadow.pdf) · [LaTeX](shadow.tex) · [中文](README.zh-CN.md) · [Project](../../README.md)

Suppose the defective set contains a member of a nonempty family $\mathcal F$ of $s$-subsets of $n$ items, plus $k$ further items. The union is all that must be recovered, even if several bases give the same union. Let $r(\mathcal F)$ be the smallest size of a set contained in exactly one member of $\mathcal F$.

Allow at most $b$ adaptive OR tests of size at least three per path, including $b=\infty$ for unrestricted testing. Write $M_b(n,d)$ for the ordinary minimax cost when only the exact count $d$ is given. For $0\le k<n-s$, the promised problem needs at least

$$
r(\mathcal F)+M_b(n-s,k)
$$

tests in the worst case. At $k=n-s$ the union is already known.

## Five-cycles

Suppose $\ell\ge1$ disjoint five-cycles each have an edge with two defective endpoints. Let $n\ge5\ell$, $2\ell\le d<n$, $m=n-2\ell$ and $k=d-2\ell$. For every budget $b$ the promised cost $T_{b,\ell}(n,d)$ satisfies

$$
T_{b,\ell}(n,d)=n-1 \quad\Longleftrightarrow\quad M_b(m,k)=m-1.
$$

The exact cost is $2\ell+M_b(m,k)$ if $b<k$. In general that expression can be too low. With one cycle at $(10,3)$ and no budget limit it gives five, while the optimum is six. The boundary equivalence itself fails for a six-cycle at $(6,3)$.

## Verification

Run `(cd lean && lake build +Budget.PairShadowShift)` from the repository root. Lean verifies the [additive bound](../../lean/Budget/PairShadowGeneral.lean), [five-cycle criterion](../../lean/Budget/PairShadowCycles.lean) and [further exact costs](../../lean/Budget/PairShadowShift.lean). The finite-budget statements cover unrestricted testing by taking the allowance at least as large as the tree height. Section 2, the six-cycle example and the comparison with [graph compression](../pairgraph/pairgraph.pdf) are proved on paper.
