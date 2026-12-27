# 上影集的可加下界与五元环的逐一检测判据

**pphy96826-coder** · [英文论文](shadow.pdf) · [LaTeX](shadow.tex) · [English](README.md) · [项目首页](../../README.zh-CN.md)

在 $n$ 个样本上，设 $\mathcal F$ 是由若干 $s$ 元子集组成的非空集合族。已知坏集由其中一员再添 $k$ 项构成。即使有多种分解，也只需找出最终坏集。若一组样本只被 $\mathcal F$ 中的一个成员包含，就能唯一指定该成员。记实现这一点所需的最少样本数为 $r(\mathcal F)$。

采用自适应无噪声 OR 检测。每条路径最多测 $b$ 次至少含三项的池，$b=\infty$ 表示不限次数。记仅知恰有 $d$ 坏时的最优最坏检测次数为 $M_b(n,d)$。当 $0\le k<n-s$ 时，带上述先验的问题在最坏情况下至少需要

$$
r(\mathcal F)+M_b(n-s,k)
$$

次检测。当 $k=n-s$ 时，并集已完全确定。

## 五元环

给定 $\ell\ge1$ 个互不相交的五元环，每个环上至少有一对相邻坏项。设 $n\ge5\ell$、$2\ell\le d<n$、$m=n-2\ell$、$k=d-2\ell$。在任意预算下，带先验的最优次数 $T_{b,\ell}(n,d)$ 满足

$$
T_{b,\ell}(n,d)=n-1 \quad\Longleftrightarrow\quad M_b(m,k)=m-1.
$$

当 $b<k$ 时，最优次数恰为 $2\ell+M_b(m,k)$。一般情形下此下界可能偏低。例如一个五元环、$(n,d)=(10,3)$、不限预算时，下界为五次，实际需要六次。若将五元环换成六元环，上述逐一检测判据在 $(6,3)$ 就会失效。

## 复验

在仓库根目录运行 `(cd lean && lake build +Budget.PairShadowShift)`。Lean 验证[可加下界](../../lean/Budget/PairShadowGeneral.lean)、[五元环判据](../../lean/Budget/PairShadowCycles.lean)和[进一步的精确值](../../lean/Budget/PairShadowShift.lean)。取不小于树高的预算即可覆盖不限预算的情况。第 2 节、六元环例子以及与[图压缩方法](../pairgraph/pairgraph.pdf)的比较在论文中证明。
