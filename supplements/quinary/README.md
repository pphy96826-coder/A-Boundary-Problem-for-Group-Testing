# Seven tests for three independent groups of five

**pphy96826-coder** · [Paper](quinary.pdf) · [LaTeX](quinary.tex) · [Verification](check.py)

Every group contains exactly one defective. A test reports whether one or more items in the chosen pool are defective. The goal is to identify all defectives by an adaptive strategy of minimum worst-case height, with no errors.

For $r$ groups of five and $s$ additional groups of four the paper gives an upper bound of $2s+\lceil7r/3\rceil$, attained with pools of size at most three. The matching lower bound holds even for unbounded pools in the following ranges.

| Group sizes | All lengths through | Last covered $r$ divisible by three | Last covered $r$ with remainder one | Last covered $r$ with remainder two |
|---|---:|---:|---:|---:|
| Only groups of five | 39 | 93 | 37 | 65 |
| Any number of groups of four | 36 | 90 | 34 | 62 |

All smaller nonnegative lengths in the same residue class are included. An independent binary group adds exactly one test. The seven-test construction never queries one designated value in any five-way symbol. This allows the same result when such a symbol represents two triples with a known positive test on one item from each.

For general lengths the lower bound is

$$
  2s+\min\left\{\left\lceil 7r/3\right\rceil,
  \left\lceil\log_2(\lambda 5^r)\right\rceil\right\},
  \qquad
  \lambda=\begin{cases}
  3328/3125 & s=0,\\
  26/25 & s>0.
  \end{cases}
$$

The ratio $2^h/N$ of the available leaves to the number of remaining possibilities forces nearly balanced rectangles when the height is small. For the sharper bound, the only unresolved outcome of the first question leaves a 13-way symbol and untouched groups of five. A fifteen-row table checks all possible next rectangles by their subset sizes. Each membership step moves to an earlier row or decreases the number of four-way factors in the current row.

## Reproduction

Run the supplied Python program with Python 3.10 or newer and the standard library. No data files are needed. The program independently checks the pools used on all 125 assignments, the arithmetic of all 49 states and 122 retention patterns in the table, and the endpoints in the three residue classes.

~~~sh
python3 check.py
~~~

## 中文摘要

若 $r$ 组各有五项，$s$ 组各有四项，每组恰有一个坏项，则至多三项的检测池可在 $2s+\lceil7r/3\rceil$ 次内完成识别。即使允许任意大小的池，在 $0\le r\le36$ 时也不能改进。若只有五项组，精确范围至少延伸到 $r=39$。
