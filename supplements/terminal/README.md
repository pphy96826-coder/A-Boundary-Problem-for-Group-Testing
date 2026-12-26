# Disjoint groups with one defective each

**pphy96826-coder** · [Paper](terminal.pdf) · [Source](terminal.tex) · [Finite checks](check_terminal.py) · [Related critical budget](../critical)

Every group contains exactly one defective. A query can test one item or two items, including a pair drawn from different groups. Ignore one-item groups. If $p$ groups have size two and the other $r$ groups have total size $w$ and size at least three each, the optimum is

$$
p+\max\left\{\left\lceil w/2\right\rceil,\left\lceil (w+2r)/3\right\rceil\right\}.
$$

In particular $r$ triples require exactly $\lceil5r/3\rceil$ tests. A further proposition bounds the effect of occasional larger queries.

The proof is in the paper. The optional standard-library check `python3 -B check_terminal.py` verifies the local responses, mixed-block cases and the three-triple construction. It does not invoke Lean. To rebuild the paper run `pdflatex -halt-on-error terminal.tex` three times.

## 中文摘要

若各组互不相交且每组恰有一坏，每次可测一项或两项，即使允许跨组配对，最优次数也恰为上式。特别地，$r$ 个三元组恰需 $\lceil5r/3\rceil$ 次。论文给出一般证明，Python 脚本复核其中的有限分类。
