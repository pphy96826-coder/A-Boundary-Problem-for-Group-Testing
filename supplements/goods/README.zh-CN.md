# 恰有 $g$ 个好项时，每池至多 $\max(1,g-1)$ 项总能达到最优次数

**pphy96826-coder** · [英文论文](goods.pdf) · [LaTeX](goods.tex) · [English](README.md) · [项目首页](../../README.zh-CN.md)

好项集合属于 $n$ 项中**任意给定的一族** $g$ 元子集。采用自适应无噪声 OR 检测，池中全为好项时结果为阴性。宽度指最大池大小，高度指已知先验后最坏情况下还需的检测次数。

设 $g\ge1$，已有一棵高度至多 $h$、宽度至多 $w\ge2$ 的树。每条可行路径最多测 $b$ 次大池，其中至多 $z$ 次阳性。大池指至少包含三项的检测池。保持高度上限 $h$，宽度、大池总次数及大池阳性次数的上限可同时取为

$$
\min\{w,\max(1,g-1)\},\qquad
\min\{b,z+\lfloor(g-1)/3\rfloor\},\qquad z.
$$

当 $g=0$ 时无需检测。对每个 $g\ge3$，仅给出若干二项池阳性的先验，就能构造必须用到宽度 $g-1$ 才能达到最优次数的例子。例如某个 28 项、九好的实例，宽度为八时还需四次，宽度减为七后需要五次。

## 给定高度是否可行

恰有两个好项时，单项检测就足够。把可行好项对作为图的边，可用删点判据确定给定高度是否可行。对每个固定的 $g\ge2$，输入已知阳性的二项池列表和高度上限，判定能否在该高度内完成检测是 NP 完全问题，即使每项的好坏在开始时都未确定。这一复杂度结论限于给定二项池信息的模型。

## 复验

在仓库根目录运行

```sh
(cd lean && lake build +Budget.WidthShortGap +TwoClique +TwoMatching)
```

Lean 覆盖[缩小检测池](../../lean/ShrinkPool.lean)、[同时限制三项指标](../../lean/Budget/JointTrim.lean)、[宽度界取等](../../lean/Budget/WidthShortGap.lean)、[图判据](../../lean/TwoPeel.lean)、[团数等式](../../lean/TwoClique.lean)与[附加独立边的等式](../../lean/TwoMatching.lean)。复杂度论证及对一般固定 $g$ 的归约在论文中证明。
