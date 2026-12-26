# One adaptive group-testing tree for several defective counts

**pphy96826-coder** · [Paper](layers.pdf) · [LaTeX](layers.tex) · [Root](../../README.md)

Suppose `d < n` and the feasible defective sets form an upward-closed family. The exact-count optimum at `d` is also the optimum when the count belongs to `d, d−2, d−4, …`. A single tree on all counts at most `d` leaves at most one undetermined bit. In particular it distinguishes any fixed family with no two sets differing by one item.

The [common tree](../../lean/Synchronization.lean), [extremal count](../../lean/ParityMax.lean), [choice of starting layer](../../lean/ParityChoice.lean), [strict counting example](../../lean/ParityGraph.lean) and [two-good-item criterion](../../lean/TwoGood.lean) are checked by `lake build +Research` in the Lean directory.

Run `python3 check_example.py` here to verify the strict counting example using an independent set of 65 inputs and a matching of 48 pairs. The two parity classes have only 49 and 64 members. These are lower bounds on leaf counts. The resulting height lower bound of seven need not be sharp.

Build the PDF by running `pdflatex -halt-on-error layers.tex` twice in this directory. It uses standard TeX Live packages.

## 中文摘要

设坏样本数上限为 d，且 d<n。若只知道坏数与 d 同奇偶，最优最坏次数与恰有 d 坏完全相同。允许先验条件，例如已知任意多个检测池阳性，只需保证给可行坏集再添坏项仍然可行。证明给出一棵同时处理所有较小层的树，在每个叶子处至多还差一个样本的状态。对一个 13 项的例子，任一奇偶类至多有 64 个输入，但可找到 65 个互不相邻的输入，排除六次策略。

若恰有两个好项，把可行的好项对作为图的边，则最优次数等于 n−1 当且仅当补图至少有三个连通分量。
