# Sharp criteria for two graph bounds in adaptive pair testing

**pphy96826-coder** · [Paper](transition.pdf) · [LaTeX source](transition.tex) · [Arithmetic checks](check.py) · [Earlier paper](../exactpairs.pdf)

Each adaptive test uses exactly two distinct items and reports whether at least one is defective. There are $g=n-d$ good items and $d\ge1$ defectives, both counts known. The optimum $F(n,d)$ is the least worst-case number of tests that identify all the defectives without error. For $g=1$ every answer is positive and recovery is impossible.

## When are the two graph bounds sharp?

Let $\ell=\lfloor g/2\rfloor-1$ and let $S(v,m)$ count the within-group pairs in a balanced partition of $v$ items into $m$ groups. For $g\ge2$ two lower bounds come from different points on a path of positive answers.

$$
T=2d+S(d,g-1),\qquad R=2d+\ell+S(d-1,g),\qquad L=\max\{T,R\}.
$$

For $g\ge4$ let $x\ge z$ be the two largest balanced parts of $d$ over $g-1$ groups. Let $a\le b\le c_0$ be the three smallest balanced parts of $d-1$ over $g$ groups. Theorem 1.1 proves both equivalences.

$$
F(g+d,d)=T\quad\Longleftrightarrow\quad \ell\le\lfloor x^2/4\rfloor+\max\{z-1,0\}.
$$

$$
F(g+d,d)=R\quad\Longleftrightarrow\quad \ell\ge ab+c_0 .
$$

For $g=2,3$ the terminal bound $T$ always holds with equality. For $g\ge4$ Appendix B.6 gives the two endpoints of the precise interval of $d$ on which $F>L$. The size of the gap is unbounded across all populations.

## Exact values

For integers $q\ge s+2$ and $s\ge0$ put

$$
D_q=(q+2)d-(g-1)\binom{q+1}2,\qquad D'_q=D_q+\ell-q(q+3)/2 .
$$

Theorem 1.2 and Appendix C give the following lower bounds.

$$
\Lambda_{q,s}=\min\left\{D_q+\binom{q-s}{2},D'_q+s+1\right\},\qquad
M_5=\min\{D_5+2,D'_5+4\}.
$$

Let $\widehat T=T$ if the terminal criterion holds and $\widehat T=T+1$ otherwise. Theorem 1.3 gives the exact optimum as the maximum of $\widehat T$, $R$, $M_5$ and the $\Lambda_{q,s}$ for $g\ge3$ whenever at least one of the following holds.

- $g\le39$, $42\le g\le47$ or $g\in\{54,55\}$.
- $d\le5g-2$.
- For some integer $q\ge4$, $g\ge2q(q-1)+2$ and $d\le(q+1)g-4$.

These ranges cover all populations with **at most 238 items**. Section 2 gives explicit grouping strategies. Terms with $q\ge d$ never improve the maximum.

| Items | Defectives | Earlier bound $L$ | Optimum $F$ |
|---|---|---|---|
| 37 | 25 | 67 | 68 |
| 97 | 73 | 229 | 230 |
| 151 | 121 | 436 | 438 |
| 201 | 161 | 581 | 582 |
| 227 | 189 | 768 | 770 |

The first interval left by these bounds is $810\le F(239,199)\le811$.

## Verification

The [Lean sources](../../../lean/Budget) prove the earlier lower bounds and grouping estimates. [RainbowResult.lean](../../../lean/Budget/RainbowResult.lean) proves $F(37,25)=68$. [RainbowBroadFormula.lean](../../../lean/Budget/RainbowBroadFormula.lean) and [RainbowNearFormula.lean](../../../lean/Budget/RainbowNearFormula.lean) establish exact values for **$g\le23$, $d\le3g$, or $n\le96$** under $g\ge2$ and $d\ge1$. [RainbowJointFormula.lean](../../../lean/Budget/RainbowJointFormula.lean) proves the unbounded gap for an explicit infinite family in `HHW.ExactPairs.unbounded_gap`.

[RainbowTerminal.lean](../../../lean/Budget/RainbowTerminal.lean) proves the full terminal criterion in `graph_exact_iff`. [RainbowLinearGap.lean](../../../lean/Budget/RainbowLinearGap.lean) gives a stronger growth estimate. For every $g\ge16{,}384$ some $d$ satisfies $F-L\ge g/32$.

The necessity of the earlier graph criterion, the general lower bounds and larger exact ranges are paper proofs. This research draft was prepared with AI assistance and has not undergone journal peer review.

Run `python3 check.py` with Python 3.10 or later and the standard library. It checks the arithmetic for all 27,966 parameter pairs with $g\ge2$, $d\ge1$, $n\le238$. Among these, 753 have $F=L+1$ and 126 have $F=L+2$. It checks the finite strategy table, both threshold formulas through $g=100{,}000$, and samples of the general inequalities. It does not search over decision trees.

To reproduce the PDF, run `pdflatex -halt-on-error transition.tex` three times in this directory using TeX Live with TikZ.

## 中文摘要

每次检测必须恰好包含两个不同的原始样本。已知有 $g\ge2$ 个好样本和 $d\ge1$ 个坏样本。本文给出两条图下界各自达到等号的充要条件，并确定了最优值严格高于这两条下界的全部参数。新的下界与分组策略共同给出 238 个样本以内的精确答案。

Lean 已验证 $F(37,25)=68$、$g\le23$ 或 $d\le3g$ 或 $n\le96$ 的精确结果，以及原先下界的加性差距可以任意大。终端图下界的充要条件已通过 Lean 验证，另一充要条件的必要性及更大区间的完整论证目前为纸面证明。本文的结论限于每次恰测两项的模型。
