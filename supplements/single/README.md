# One known positive pool and the strict boundary

**pphy96826-coder** · [Paper](single.pdf) · [Source](single.tex) · [Lean](../../lean/Single/Plateau.lean)

Let $H_s(n,d)$ be the minimax cost when a given pool of size $s$ is known to be positive. Write $B(d)$ for the usual unrestricted boundary. After $B(k+1)=B(k)+3$, a change to a two-item increment is equivalent to a disjunction of three finite conditions. Their precise budgets and side conditions appear in Theorem 1.1.

In particular if $a=B(k)$ and the last increment was three, either $H_3(a+4,k)\ge a$ or $H_4(a+2,k)\ge a$ suffices to force another increment of three. The paper does not establish that these inequalities always hold.

Run `lake build +Single.Plateau +Beyond.Thirteen` in the [Lean project](../../lean). See [the local equivalence](../../lean/Single/Local.lean), [the reduction for all later counts](../../lean/Single/Reduction.lean) and [the plateau criterion](../../lean/Single/Plateau.lean). Run `pdflatex -halt-on-error single.tex` three times to rebuild the PDF.

## 中文摘要

设 $B(k)=a$ 且 $B(k+1)=a+3$。若下一个增量只有 2，三个特定的双阳性池问题至少一个满足文中条件。反向也成立。若给定一个阳性三元池时 $H_3(a+4,k)\ge a$，或给定一个阳性四元池时 $H_4(a+2,k)\ge a$，就能推出下一个增量仍为 3。这给出严格问题的等价归约和充分条件。
