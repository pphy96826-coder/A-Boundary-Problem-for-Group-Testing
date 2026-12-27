# Adaptive group testing with exactly two items per test

**pphy96826-coder** · [Paper](exactpairs.pdf) · [LaTeX source](exactpairs.tex) · [Numerical check](check.py) · [Project](../../README.md)

Each physical test contains exactly two distinct items from the original population and is positive when at least one is defective. The number of defectives is known and all inputs must be identified without error. Write $F(n,d)$ for the minimum worst-case number of tests among $n$ items with $d$ defectives.

For $1\le d<n/2$ we prove

$$
F(n,d)=\left\lfloor\frac{n+3d}{2}\right\rfloor-1.
$$

Within [Conjecture 4.4 of Cariolaro, Shen and Zhang](https://arxiv.org/pdf/1407.3631#page=6), the proposed value is exact for $d=3$ and for $d=4$ with even $n$. It is too high in all other cases of the conjectured range. At the smallest counterexample $F(11,4)=10$, while the proposed value is 11.

Let $g=n-d\ge2$ count the good items. Let $S(s,m)$ be the minimum number of within-group pairs when splitting $s$ items into $m$ groups, allowing empty groups. Sections 4 and 5 give the exact cost

$$
F(n,d)=2d+\max\{S(d,g-1),\ \lfloor g/2\rfloor-1+S(d-1,g)\}
$$

whenever $3d\le2n$ or $d>(g-1)(\lfloor g/2\rfloor-1)$. The same formula holds at every density for $2\le g\le11$ and $14\le g\le17$. This settles all instances with at least two good items and $n\le36$. If $g=1$, recovery is impossible.

## Reproduction

From this directory run `python3 check.py` with Python 3.10 or later and the standard library. The script checks a ten-test strategy on all 330 inputs at $(11,4)$ and compares the two graph estimates with the optimized grouping strategy up to 80 items. The script also verifies the linear-time optimization in Section 5.1 against a separate enumeration. The first gap between the lower bound and the optimized grouping bound occurs at $(37,25)$, where $67\le F(37,25)\le68$. The [companion paper](extended/README.md) closes this gap and proves $F(37,25)=68$. See also the Lean theorem `HHW.ExactPairs.exact_37_25`.

Run `lake build +Research +Audit` in the [Lean directory](../../lean) with Lean 4.33.1. The main entry points are [PairResult](../../lean/Budget/PairResult.lean), [PairCounting](../../lean/Budget/PairCounting.lean), [PairTuran](../../lean/Budget/PairTuran.lean), [PairShadow](../../lean/Budget/PairShadow.lean), [PairDense](../../lean/Budget/PairDense.lean), [PairRegions](../../lean/Budget/PairRegions.lean), [PairCoverage](../../lean/Budget/PairCoverage.lean) and [PairOptimal](../../lean/Budget/PairOptimal.lean). Section 6 lists formalized results. The script separately checks the optimized numerical bounds.

To rebuild the PDF run `pdflatex -halt-on-error exactpairs.tex` three times. The document uses standard TeX Live packages.

## 中文摘要

每次必须恰测两项，两项不同，且都来自原始样本。检测到好项后可用它搭配其他项模拟单测。若坏项数 $d$ 已知且 $1\le d<n/2$，则最优最坏次数恰为 $\lfloor(n+3d)/2\rfloor-1$。这确定了原预印本猜想 4.4 全部适用范围内的答案。最小反例为 11 项中 4 坏，恰需 10 次，猜想给出 11 次。

论文第 4、5 节利用阳性对图上的独立集给出两条下界，并通过分组构造将精确结果推广到 $3d\le 2n$ 且至少有两个好项的情形，以及另一部分高密度情形。若好项数介于 2 到 11 或 14 到 17，上方含 $S$ 的公式也适用。这给出了 36 项以内所有实例的精确答案。仅一个好项时无法识别。Lean 还验证了第 5.1 节的分组优化和充要判据。首个上下界分离的实例为 $67\le F(37,25)\le68$。[后续论文](extended/transition.pdf)已证明 $F(37,25)=68$，Lean 中对应 `HHW.ExactPairs.exact_37_25`。复验脚本逐一核对了最小反例的 330 种输入。这个模型与主文的任意大小混合检测模型不同。
