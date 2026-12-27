# Positive triples with one extra defective and a forest lower bound

**pphy96826-coder** · [Paper](forest.pdf) · [LaTeX](forest.tex) · [中文](README.zh-CN.md) · [Project](../../README.md)

In adaptive noiseless OR testing, call a pool large if it contains at least three items. An allowance $b$ limits the number of future large tests on each feasible path. Write $M_b(n,d)$ for the ordinary worst-case optimum with exactly $d$ defectives, and $T_b$ for the remaining cost after the specified positive answers.

Take $k$ disjoint positive pools of size at least two. Further known positive pairs join different pools, using each item as an endpoint at most once. If the graph on the pools is a forest with $c$ components, including isolated pools, then

$$
T_b\ge c+M_b(n-k,d-k)\qquad(k\le d<n).
$$

This holds even for $b=\infty$. In the case of $k\ge2$ disjoint positive triples, no links, $f$ free items and **$k+1$ defectives in total**, singletons and pairs give the exact cost

$$
T_0=\begin{cases}
2k+\max\{2,\lceil f/2\rceil\},& f\ge1,\\
2k+1+\mathbf 1_{\{3\le k\le5\}},& f=0.
\end{cases}
$$

## A sufficient condition for a strict counterexample

On $3d-2$ items let $C_d(k)$ be the remaining unrestricted cost given $k$ disjoint positive triples and exactly $d$ defectives. For any $d\ge17$, if $k+C_d(k)\le3d-3$ for every $0\le k\le d-1$, then $M_\infty(3d+2,d+1)\le3d$. This would save a test in the strict region. The paper gives no $d$ meeting this condition.

Section 5 also allows a path of positive pairs attached to a triple. In that family, for $d\ge8$ the maximum of prior test count plus remaining cost falls from $3d-1$ to $3d-2$ when one future large test is allowed. The prior triples count towards height in this comparison and do not use the future allowance.

## Verification

Run `python3 -B verify_forest.py` here with Python 3.10 or later and assertions enabled. The [checker](verify_forest.py) excludes three small cases by exhaustive search and replays [two pair trees and 53 further trees](forest.xz). The latter 53 cover 326,469 inputs. The forest inequality and the formula for $f\ge1$ have paper proofs independent of these computations. This supplement supplies no Lean certificate.
