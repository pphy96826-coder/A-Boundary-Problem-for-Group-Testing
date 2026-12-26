# Exactly three good items

**pphy96826-coder** · [Paper](threegood.pdf) · [Source](threegood.tex) · [Lean](../../lean/ThreeExact.lean)

The possible good triples form a hypergraph. At any vertex take the graph of pairs that complete it to a feasible triple. Delete the vertex if the complement of this graph has at most two connected components. For $n\ge4$, a height of at most $n-2$ is possible exactly when some order of such deletions reaches four vertices. The order can matter.

Run `lake build +ThreeExact +FourGood` from [lean](../../lean) to check the criterion and a [four-good-item example](../../lean/FourGood.lean) where restricting the opening to a singleton loses a test. Rebuild the PDF by running `pdflatex -halt-on-error threegood.tex` three times.

## 中文摘要

在所有先验允许的三元好项集合中，考察某一点的链接图，补图最多有两个连通分量时允许删去该点，并保留不含该点的三元组。能否找到一种顺序删到只剩四点，恰好判定能否比 $n-1$ 少测一次。不同删除顺序可给出不同结果。
