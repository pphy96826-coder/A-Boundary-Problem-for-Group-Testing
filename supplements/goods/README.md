# With exactly $g$ good items, width $\max(1,g-1)$ always suffices

**pphy96826-coder** · [Paper](goods.pdf) · [LaTeX](goods.tex) · [中文](README.zh-CN.md) · [Project](../../README.md)

The good set belongs to **any prescribed family** of $g$-subsets of an $n$-item population. An adaptive noiseless OR test is negative exactly when all its items are good. Width is the largest pool size. Height counts only the tests still needed after the prior information is given.

For $g\ge1$, suppose a strategy has height at most $h$ and width at most $w\ge2$. On each feasible path allow at most $b$ large tests (size at least three), at most $z$ of them positive. The same height bound can be achieved with the following limits on width, total large tests and positive large tests, respectively.

$$
\min\{w,\max(1,g-1)\},\qquad
\min\{b,z+\lfloor(g-1)/3\rfloor\},\qquad z.
$$

No tests are needed for $g=0$. For every $g\ge3$, some histories of positive pair tests require the full width $g-1$ to attain optimal height. In one 28-item example with nine good items, width eight needs four further tests, while width seven needs five.

## Deciding the height

For two good items, singletons suffice. The feasible good pairs form a graph, and a vertex deletion criterion determines whether a given depth suffices. For every fixed $g\ge2$, deciding this question from a list of known positive pairs and a height bound is NP-complete, even when every item's status is initially uncertain. The question concerns instances with supplied pair information.

## Verification

Run the following from the repository root.

```sh
(cd lean && lake build +Budget.WidthShortGap +TwoClique +TwoMatching)
```

Lean covers [shortening](../../lean/ShrinkPool.lean), [simultaneous limits](../../lean/Budget/JointTrim.lean), [sharpness](../../lean/Budget/WidthShortGap.lean), the [graph criterion](../../lean/TwoPeel.lean) and the [clique](../../lean/TwoClique.lean) and [matching](../../lean/TwoMatching.lean) identities. The complexity arguments and the extension to fixed $g$ are proved on paper.
