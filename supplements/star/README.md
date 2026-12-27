# When can a partition remove every positive-pool constraint?

**pphy96826-coder** · [Paper](star.pdf) · [LaTeX](star.tex) · [中文](README.zh-CN.md) · [Project](../../README.md)

Consider adaptive noiseless OR testing on $m+r$ items with exactly $d+r$ defectives and a collection of pools known to be positive. Fix $m$ items to retain and an order for deleting the other $r$. Each exchange in Section 2 reduces the item and defective counts by one. The end goal is the ordinary problem with all $d$-subsets of the retained items feasible.

For $0<d\le m$, such a chain of exchanges exists **if and only if** there is a partition into $m$ blocks satisfying both conditions.

1. Each block contains exactly one retained item.
2. Each positive pool of size at most $m-d$ contains two distinct items from the same block.

Larger pools are automatically positive. For $0<d<m$, a qualifying partition proves a lower bound of $r+M(m,d)$ tests, where $M(m,d)$ is the ordinary worst-case optimum. Equality holds when the constraints are all within-block positive pairs. The criterion is specific to the exchange argument.

## A restriction on any first strict counterexample

If individual testing first ceases to be optimal in $d<n<3d$ at some defective count $d$, the first failing population there is $3d-1$. In an optimal tree at that instance, suppose the first pool has size at least three. Following positive answers, the first three pools must then each have size at least three and intersect pairwise in at most one item. The existence of such a counterexample remains open.

## Verification

Run `(cd lean && lake build +StarExact +StarPath)` from the repository root. The Lean sources cover the [exchange lemma](../../lean/Star.lean), [one-step criterion](../../lean/StarExact.lean), [partition criterion and sharpness](../../lean/StarChain.lean), and [path bounds](../../lean/StarPath.lean), including paths with both positive and negative answers. The [main paper](../../paper/main.pdf) gives the boundary results used in the application.

## Retaining some positive pools

The appendix gives a descent with retained pools. Consider a hypothetical tree of height $3t-2$ at $(3t+1,t)$ with $t\ge10$ and $B(t)=3t-1$. If its third query following two positives uses at most two items, the first two queries are disjoint triples and the third takes one item from each. See [StarThird](../../lean/StarThird.lean) and [StarDescent](../../lean/StarDescent.lean).
