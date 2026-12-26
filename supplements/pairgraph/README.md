# Prior positive pairs and individual testing

**pphy96826-coder** · [Paper](pairgraph.pdf) · [Source](pairgraph.tex) · [Lean](../../lean/PairGraph.lean) · [Related path formula](../blocks)

Every edge of a known graph records a pair with at least one defective item. Let $g\ge2$ be the number of good items, and let $c$ count connected components including isolated vertices. Individual height $n-1$ is necessary exactly when

$$
c>g \quad\text{and}\quad M(c,c-g)=c-1.
$$

The second test of the criterion uses ordinary group testing with no prior information. A spanning forest suffices for the upper construction. Completing each component to a clique gives a matching lower bound at the boundary.

Run `lake build +Research` from [lean](../../lean). See [Clique.Classification](../../lean/Clique/Classification.lean) for the collapse condition, [PairGraph](../../lean/PairGraph.lean) for the criterion and [Hypergraph](../../lean/Hypergraph.lean) for extensions. The verification section distinguishes further paper proofs. To rebuild the PDF run `pdflatex -halt-on-error pairgraph.tex` three times.

## 中文摘要

预先已知一些二元池为阳性，将它们画成图的边。好项数为 $g\ge2$，计入孤立点的连通分量数为 $c$。逐测高度仍然必要，当且仅当 $c>g$，且无先验的 $c$ 项中恰有 $c-g$ 坏时逐测最优。
