# Exact path costs for simultaneous clique expansion

**pphy96826-coder** · [Paper](blocks.pdf) · [Source](blocks.tex) · [Lean](../../lean/Multi/Expansion.lean) · [Prior positive pairs](../pairgraph)

Replace each original item $i$ by a disjoint block $C_i$. A defective item becomes an all-defective block. A good item becomes a block with one good member in an unknown position. For each input add $|C_i|-1$ to the original path length once for each item that is tested or good. Minimizing the maximum of this adjusted path length over the original strategies gives the exact optimal height after expansion.

The lower bound permits tests spanning several blocks. The [main theorem](../../lean/Multi/Expansion.lean) applies to arbitrary candidate families. [Path](../../lean/Multi/Path.lean) and [Deepest](../../lean/Multi/Deepest.lean) give coverage consequences. Run `lake build +Research` in [lean](../../lean) or `pdflatex -halt-on-error blocks.tex` three times here to rebuild the paper.

## 中文摘要

把原标签换成不交的块。原标签为坏时整块全坏，为好时块中仅一项为好，位置未知。每条路径对被问过或实际为好的标签 $i$ 加收 $|C_i|-1$，重复出现只算一次。对原问题所有策略最小化这个最坏代价，恰好得到扩张后的最优高度。
