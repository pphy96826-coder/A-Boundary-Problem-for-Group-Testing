# Exactly three good items

**pphy96826-coder** · [Paper](threegood.pdf) · [Source](threegood.tex) · [Lean](../../lean/ThreeExact.lean)

The possible good triples form a hypergraph. At any vertex take the graph of pairs that complete it to a feasible triple. Delete the vertex if the complement of this graph has at most two connected components. For $n\ge4$, a height of at most $n-2$ is possible exactly when some order of such deletions reaches four vertices. The order can matter.

Run `lake build +ThreeExact +FourGood` from [lean](../../lean) to check the criterion and a [four-good-item example](../../lean/FourGood.lean) where restricting the opening to a singleton loses a test. Rebuild the PDF by running `pdflatex -halt-on-error threegood.tex` three times.

## 中文摘要

在所有先验允许的三元好项集合中，考察某一点的链接图，补图最多有两个连通分量时允许删去该点，并保留不含该点的三元组。能否找到一种顺序删到只剩四点，恰好判定能否比 $n-1$ 少测一次。不同删除顺序可给出不同结果。

## Other prior families

Sections 5 and 6 discuss the opening query with more good items. For every $g\ge4$ there is a family on which restricting the first query to a singleton loses a test. For a different restriction, suppose all excluded defective sets share an item and $d\ge2$, $n\ge d+2$. If the promise helps, it saves exactly one test, leaving cost $M(n-1,d)$. See the [paper](threegood.pdf) for the precise hypotheses.

第五、六节讨论了更一般的先验。对每个 $g\ge4$ 都有实例使得首测限定为单项会多花一次。若所有被排除的坏项集合有公共项，且 $d\ge2$、$n\ge d+2$，则这种先验一旦有效，恰好节省一次。
