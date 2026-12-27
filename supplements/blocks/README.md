# Exact path costs for simultaneous clique expansion

**pphy96826-coder** · [Paper](blocks.pdf) · [LaTeX](blocks.tex) · [Lean](../../lean/Multi/Expansion.lean) · [Prior positive pairs](../pairgraph)

Replace each label $i$ by a disjoint block $C_i$. If $i$ is defective, all members are defective. If it is good, exactly one member is good and its position is unknown. A path on the original labels pays its length plus $|C_i|-1$ once for each label that is tested or good. Minimizing the maximum path cost over the original trees gives the exact height for identifying all physical defectives, even when queries can meet several blocks.

| Result | Lean source |
| --- | --- |
| Exact weighted path formula | [Price](../../lean/Multi/Price.lean) and [Expansion](../../lean/Multi/Expansion.lean) |
| Stabilization for one block | [Schedule](../../lean/Clique/Schedule.lean) |
| When expansion costs add after every outside history | [Universal](../../lean/Multi/Universal.lean) and [Physical](../../lean/Multi/Physical.lean) |
| Complete layers and a graph criterion for two defectives | [Uniform](../../lean/Multi/Uniform.lean) and [Edges](../../lean/Multi/Edges.lean) |
| Long paths witnessing each defective | [Path](../../lean/Multi/Path.lean), [Deepest](../../lean/Multi/Deepest.lean) and [Private](../../lean/Multi/Private.lean) |
| Lower bound on the positive sibling of a negative answer | [Witness](../../lean/Multi/Witness.lean) |
| Minimum size bound on prescribed positive pools | [Width](../../lean/Clique/Width.lean) |

For universal addition we consider histories using only labels with singleton blocks and leaving at least two possible original inputs. On a full exact layer with $0\le d<n$, every correct tree has a path of length at least $M(n,d)$ on which each defective is the unique hit of some positive test. This gives at least $d$ distinct positive tests on that path. The paper gives the corresponding statements with prior positive pools and discusses the earlier last-negative argument.

Run the following from [lean](../../lean).

~~~sh
lake build +Multi.Edges +Multi.Deepest +Multi.Private +Clique.Schedule +Clique.Width
~~~

To rebuild the paper, run the following in this directory.

~~~sh
for pass in 1 2 3; do pdflatex -halt-on-error blocks.tex; done
~~~

## 中文摘要

将每个标签换成互不相交的块。原标签为坏时整块全坏，为好时块中恰有一个好项，位置未知。对原树的每条路径，在测试次数之外，对测过或实际为好的标签 $i$ 加收一次 $|C_i|-1$。最小化最大路径代价，恰得展开问题的最优测试次数。

只测单项块、且仍有至少两个原始候选的任意历史下，各块代价何时都能相加，只需检查至多两个双项块。若原候选坏集大小统一且允许展开任何标签，这一性质等价于候选族包含其支持上所有该大小的集合。另证在恰有 $d<n$ 个坏项的满层上，每棵正确树均有一条长度至少为 $M(n,d)$ 的路径，路径上每个坏项都在某个测试中成为唯一命中的坏项。
