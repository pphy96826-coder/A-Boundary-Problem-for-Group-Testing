# One extra large test and a square-height criterion for the strict one-third question

**pphy96826-coder** · [Paper](extra.pdf) · [LaTeX](extra.tex) · [中文](README.zh-CN.md) · [Project](../../README.md)

With exactly $d$ defectives among $n$ items, let $M_b(n,d)$ be the minimum worst-case number of adaptive noiseless OR tests if each feasible path may contain at most $b$ tests of size at least three. Either answer uses a unit of this allowance. Write $M$ for unrestricted testing.

## The main text uses $b=d+1$

For $d\ge1$ and $n\ge128(d+1)^4$, Theorem 1.1 decides whether $M_{d+1}(n,d)\le h$ using $d$ integer divisions once the [finite boundary constants](../critical/critical.pdf) are known. Section 5 gives a translation law and explicit formulas for the first three counts. For example, $M_3(n,2)=\lceil(3n+43)/13\rceil$ for $n\ge624$.

## The appendices use $b=d$

The unrestricted assertion $M(n,i)=n-1$ for all $1\le i<n<3i$ is **equivalent** to

$$
M_d(2d^2+3d+4,d)=(d+1)^2
$$

for every $d\ge1$, or equivalently for arbitrarily large $d$. This reduction leaves the strict question open.

A second sparse family gives a pointwise test. For $d\ge9$ put $L_d=2d^2+3d+12$ and $H_d=(d+1)^2+4$. Then $M_d(L_d,d)\le H_d$ and

$$
M_d(L_d,d)<H_d
\quad\Longleftrightarrow\quad M_{d-1}(3d-1,d)\le3d-3.
$$

The right side retains the **$d-1$ allowance**. A strict saving on the left implies an unrestricted saving at $(3d-1,d)$. Equality on the left proves unrestricted individual optimality for every $1\le i<n<3i$ with $n\le3\lfloor d/3\rfloor+7$.

## Verification

Run `(cd lean && lake build +Budget.Extra +Budget.ExtraSquarePoint)` from the repository root. The Lean proofs include the [integer criterion](../../lean/Budget/ExtraExact.lean), [translation](../../lean/Budget/ExtraPeriod.lean), [small counts](../../lean/Budget/ExtraFew.lean), [global equivalence](../../lean/Budget/ExtraSquare.lean) and [pointwise implications](../../lean/Budget/ExtraSquarePoint.lean).

## Recovering a threshold from the preceding defective count

The following criterion holds for every $n>d\ge0$ precisely when $w\ge4$. The costs $M$ are unrestricted.

$$
d_\ast(n+w+1)\le d+1 \ \Longleftrightarrow\ M(n+w,d)-M(n,d)\ge w-1.
$$

All shorter windows fail at $n=30-w,d=9$. Indeed $d_\ast(31)=11$, while the costs at 27 through 30 items are $25,26,26,27$. See [the difference formula](../../lean/Budget/ExtraWindow.lean) and [its sharpness](../../lean/Beyond/Window.lean). The budgeted criterion also admits [sampling at triangular numbers](../../lean/Budget/ExtraTriangle.lean).
