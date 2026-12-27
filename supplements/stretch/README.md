# Exact costs with disjoint positive triples

**pphy96826-coder** · [Paper](stretch.pdf) · [LaTeX](stretch.tex) · [Lean implications](Stretch.lean) · [Opening lemma](Opening.lean) · [中文摘要](#中文摘要)

In unrestricted noiseless adaptive OR testing, with the number of defectives fixed in advance,

$$
M(33,10)=M(34,10)=M(35,10)=30,\qquad
M(36,11)=M(37,11)=M(38,11)=33.
$$

Together with the earlier [boundary result](../../paper/main.pdf), this gives the entire columns for $d=10,11$ and $d<n\le3d+5$. The cost is $\min\{n-1,2d+\lfloor n/3\rfloor-1\}$ except at $n=3d$, where it is $3d-2$.

## Prior positive triples

Let $T(n,d,k)$ be the minimum worst-case number of further tests when $k$ specified disjoint triples are known positive and there is no other information beyond $n,d$. In particular, $T(n,d,0)=M(n,d)$. Each entry applies to all three populations in its row.

| Population $n$ | Defectives $d$ | Allowed $k$ | $T(n,d,k)$ |
|---|---:|---|---:|
| 27–29 | 9 | 4–7 | $26-k$ |
| 30–32 | 10 | 5–7 | $29-k$ |
| 33–35 | 11 | 6–7 | $32-k$ |
| 36–38 | 12 | 7–8 | $35-k$ |
| 27–29 | 8 | 0–4 | $24-k$ |
| 30–32 | 9 | 0–5 | $27-k$ |
| 33–35 | 10 | 0–6 | $30-k$ |
| 36–38 | 11 | 0–6 | $33-k$ |

The table covers 108 triples $(n,d,k)$, including previously known cases. It uses 36 lower bounds at left endpoints. The [width-four construction](../shift) supplies the matching upper bounds at right endpoints, including when the positive triples cost no tests. Fixing extra items good covers intermediate populations.

**Restriction on optimal openings.** For $9\le d\le12$, follow the positive branch of each of the first $d-5$ tests in any height-$(3d-2)$ tree on $3d$ items. Some nonempty subcollection of $j$ of these pools must have union of size at most $3j-1$. Otherwise one could choose disjoint triples inside the tested pools. Requiring every chosen triple to be positive would leave too little height by the first four rows. The [paper](stretch.pdf) proves the matching argument for overlapping pools.

## Reproduction

Use Bash, Python 3.10 or later with assertions enabled, and a C++17 compiler with 128-bit integers and GCC-compatible bit operations. Python uses only the standard library. From the repository root run

```sh
bash supplements/stretch/run.sh
```

The checker compiles [reach.cpp](reach.cpp), then runs [check.py](check.py). It requires the existing [eight-defective checker](../odd/second), including `verify.py`, `seed.py`, `seed6.cert`, `seed7.cert`, `direct23.cert`, `direct26.cert`, `proof27.cert`, `direct30.cert` and `direct33.cert`. All those certificates are rechecked. Set `CXX` or `PYTHON` to select tools and `SDKROOT` if a specific macOS SDK is needed. The expected final line is

```text
Verified 49498 expanded states and all 36 endpoints.
```

The [finite verification guide](../finite) explains the two-region traversal, parity counts and weighted leaf inequalities. The [second eight-defective verification](../odd/second) gives the additional mixed-test inequality. Sections 4 and 5 of the [paper](stretch.pdf) prove the five-item reduction, transportation of earlier lower bounds and the order in which they become available. A line of an expansion file proposes a state `(n,d,k,E,t)`, where `E` lists the other components as tuples of local bit masks. It is accepted only after every informative first test has been excluded.

| File | Expansion hints |
|---|---:|
| [proof30.cert](proof30.cert) | 739 |
| [proof33.cert](proof33.cert) | 22,275 |
| [triple.cert](triple.cert) | 463 |
| [k11.cert](k11.cert) | 74 |
| [proof36.cert](proof36.cert) | 20,845 |
| [k12.cert](k12.cert) | 1,243 |

All 45,639 hints here are distinct and must be used. The total of 49,498 includes expansions obtained from the shared files. The 17 lines of [early.cert](early.cert) only direct selected states from the first stage to the second. Each is matched on full masks and parameters. The $k=0$ traversal at 36 items must use all 17. Each of the seven traversals at that population has a separate emission count. Their union has 694 distinct states, every one checked by the second stage.

### Lean

Run `bash verify.sh supplement-lean` at the project root to include the [canonical triples](StretchCore.lean), [explicit bounds](StretchPrior.lean) and [arbitrary relabelings](StretchLabels.lean). The following 39 entries have unconditional Lean proofs.

| $n$ | $d$ | $k$ |
|---|---:|---:|
| 27–29 | 8 | 0–4 |
| 30–32 | 9 | 0–5 |
| 27–29 | 9 | 5–6 |

For just the conditional statements and the opening obstruction, run

```sh
cd lean
lake build +Beyond.Flats +Budget.WidthSparseCore
lake env lean ../supplements/stretch/Stretch.lean
lake env lean ../supplements/stretch/Opening.lean
```

[Stretch.lean](Stretch.lean) proves `marked_upper` without numerical lower-bound assumptions. It uses [WidthShift.front](../../lean/Budget/WidthShiftCore.lean). The statements `marked_exact`, `ten`, `eleven` and `column` expose the finite lower bounds as hypotheses. Those bounds are proved by the C++ and Python calculation above. The remaining entries of the table use the external finite calculation.

[Opening.lean](Opening.lean) proves the distinct representatives theorem and its three-copy form. Given the matching finite lower bound, `obstruction` proves that for any continuation at a positive history some label set $B$ contains more than $|B|/3$ of the tested pools, counted with multiplicity. Taking all those pools gives the union bound above.

To rebuild the paper, run `pdflatex -interaction=nonstopmode -halt-on-error stretch.tex` three times in this directory.

## 中文摘要

在恰有 $d$ 个坏项的自适应、无噪声、零错 OR 检测中，池大小不限。10 坏时，33 至 35 项均恰需 30 测。11 坏时，36 至 38 项均恰需 33 测。表中 $k$ 指事先已知的互不相交阳性三元池个数，列出 108 个精确值，含已有结果。

当 $9\le d\le12$ 时，$3d$ 项最优树沿全阳性路径的前 $d-5$ 测中，必存在 $j\ge1$ 个池，合计覆盖至多 $3j-1$ 项。该结论也适用于重叠池。有限下界由 C++ 和 Python 复验。Lean 证明通用上界、三重匹配，以及从这些下界推出各段精确值和阳性开头限制的蕴含。

其中 39 个值可用 [Lean 无条件复验](StretchPrior.lean)，并有[任意重标号引理](StretchLabels.lean)。十坏和十一坏新增的六个无先验数值仍依赖程序证书。
