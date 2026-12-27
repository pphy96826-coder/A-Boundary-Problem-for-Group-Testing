# A linear gap for two graph bounds in adaptive pair testing

**pphy96826-coder** · [Paper](lineargap.pdf) · [LaTeX source](lineargap.tex) · [Independent checks](check.py)

Every test uses exactly two distinct items. The good count $g$ and
defective count $d$ are known. Write $F(g+d,d)$ for the least
worst-case number of tests and $L(g,d)$ for the larger of the two
graph lower bounds in equation (2) of the paper.

At each fixed $g\ge3$, the largest difference
$\Delta(g)=\max_{d\ge1}(F(g+d,d)-L(g,d))$ satisfies

$$
 \frac{13g-147\sqrt g-200}{378}\le\Delta(g)\le\lfloor g/2\rfloor-1 .
$$

For every $g\ge16\,384$, some $d$ therefore has a discrepancy of
at least $g/32$. The witness at $g=16\,384$ is $d=2\,080\,769$
and the sharper finite inequality guarantees at least 514 additional
tests. Proposition 6.1 improves the asymptotic upper bound and gives

$$
 \frac{13}{378}\le\liminf_{g\to\infty}\frac{\Delta(g)}g
 \le\limsup_{g\to\infty}\frac{\Delta(g)}g
 \le\frac{3-2\sqrt2}{2}.
$$

These results concern exact pairs. They do not settle the one-third
question for unrestricted adaptive group testing.

## Verification

The Lean proofs use the namespace `HHW.ExactPairs`. In the Budget
directory, `RainbowQuadratic` proves `two_slope_bound` and `quadratic_profile`.
`RainbowLinearGap` proves `quadratic_gap`, `gap_window`, `gap_upper`, `linear_gap`
and `linear_gap_32`. The additional upper bound in Proposition 6.1 and
the asymptotic deductions are proved on paper.

Run `python3 check.py` with Python 3.10 or later and no third-party packages.
The program checks the completed-square identity on an interpolation
grid, all 33,867 marked simple graph instances through five vertices,
the witness arithmetic for $3\le g\le100\,000$, and 127,556 intervals
for the grouping upper bound through $g=4096$. It does not enumerate
decision trees.

To rebuild the PDF, run `pdflatex` twice on `lineargap.tex`.

## 中文摘要

在每次恰测两项的自适应检测中，固定好样本数 $g$，让坏样本数 $d$ 变化。最优检测次数超过两条图下界最大值的差距，最大可达 $g$ 的线性量级。对每个 $g$ 都给出显式构造。特别地，当 $g$ 至少为 16,384 时，差距至少可达 $g/32$。这一结论已通过 Lean 验证。更紧的渐近上界见文末命题 6.1，不涉及对原始不限池大小问题的判定。
