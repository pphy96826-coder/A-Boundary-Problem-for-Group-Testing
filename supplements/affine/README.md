# Exact formulas and bounds when the large-test allowance equals the defective count

**pphy96826-coder** · [Paper](affine.pdf) · [LaTeX](affine.tex) · [中文](README.zh-CN.md) · [Project](../../README.md)

Let $M_b(n,d)$ be the minimum worst-case number of adaptive noiseless OR tests to identify exactly $d$ defectives among $n$ items. Each path may use at most $b$ tests of size at least three. For every $n\ge3$,

$$
M_2(n,2)=\min\{n-1,\lceil(n+7)/3\rceil\}+\mathbf 1_{\{8,11,14\}}(n).
$$

The three exceptional costs are $6,7,8$, respectively.

For $b=d=3$ and $n\ge4$, the [Lean proof](../../lean/Budget/Three.lean) gives

$$
M_3(n,3)=\min\{n-1,\lceil3(n+10)/8\rceil\}+\mathbf 1_{\{11,14,22\}}(n).
$$

## General bounds at the critical budget

For $1\le d<n$, let $B_b(i)$ be the largest population at which individual testing is optimal for $i$ defectives under budget $b$. Following the [critical-budget paper](../critical/critical.pdf), put

$$
G_d=\sum_{i=1}^d(3i-B_{i-1}(i)),\qquad
L_d(n)=\left\lceil\frac{d(n+3d+1)-G_d}{2(d+1)}\right\rceil .
$$

* If $2(n+G_d)\ge d^2+3d+6$, then $M_d(n,d)\ge L_d(n)$.
* If $n+G_d\ge2d^2+2d+1$ and $G_d\equiv d+1\pmod 2$, equality holds. The case $(14,2)$ shows why dropping the parity condition fails.

Section 1 also treats disjoint pools known to be positive. A key step applies even without a budget. For $n\le4d+2$, every correct tree of height $h\le n-2$ satisfies $2n+8d\le5h+8$.

## Verification

Run the following from the repository root.

```sh
(cd lean && lake build +Budget.Affine +Budget.TwoTwo +Budget.Three)
python3 -B supplements/affine/check_affine.py
```

[Affine.lean](../../lean/Budget/Affine.lean) proves the general bounds and checks all 138 finite cases of the height inequality by kernel reduction. [TwoTwo.lean](../../lean/Budget/TwoTwo.lean) proves the two-defective formula, checking explicit trees at $n=10,13$. The more general construction in Lemma 4.2 has a paper proof. The optional [Python replay](check_affine.py) checks the finite recursion and integer comparisons independently of Lean.
