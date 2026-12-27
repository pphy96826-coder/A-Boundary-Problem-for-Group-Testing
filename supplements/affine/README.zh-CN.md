# 大池额度等于坏项数时的精确公式与一般界

**pphy96826-coder** · [英文论文](affine.pdf) · [LaTeX](affine.tex) · [English](README.md) · [项目首页](../../README.zh-CN.md)

在 $n$ 项中找出全部坏项，已知恰有 $d$ 个坏项。每次检测无噪声，只报告池中是否有坏项，下一次可依此前结果选择。每条路径最多测 $b$ 次大池，每个大池至少有三项。记最优最坏检测次数为 $M_b(n,d)$。对所有 $n\ge3$，

$$
M_2(n,2)=\min\{n-1,\lceil(n+7)/3\rceil\}+\mathbf 1_{\{8,11,14\}}(n).
$$

三个例外规模 $8,11,14$ 的最优次数依次为 $6,7,8$。

在 $b=d=3$ 时，若 $n\ge4$，[Lean 证明](../../lean/Budget/Three.lean)给出

$$
M_3(n,3)=\min\{n-1,\lceil3(n+10)/8\rceil\}+\mathbf 1_{\{11,14,22\}}(n).
$$

## 一般坏项数下的临界预算

设 $1\le d<n$。记 $B_b(i)$ 为在恰有 $i$ 坏、预算为 $b$ 时逐一检测仍最优的最大总项数。沿用[临界预算论文](../critical/critical.pdf)中的记号，

$$
G_d=\sum_{i=1}^d(3i-B_{i-1}(i)),\qquad
L_d(n)=\left\lceil\frac{d(n+3d+1)-G_d}{2(d+1)}\right\rceil .
$$

* 当 $2(n+G_d)\ge d^2+3d+6$ 时，$M_d(n,d)\ge L_d(n)$。
* 当 $n+G_d\ge2d^2+2d+1$ 且 $G_d\equiv d+1\pmod 2$ 时，上式取等。$(14,2)$ 说明不能直接去掉奇偶条件。

第 1 节还处理事先已知若干互不相交的池均为阳性的情形。证明中的一个引理对不限预算的检测树同样成立。当 $n\le4d+2$ 时，任何高度 $h\le n-2$ 的正确检测树都满足 $2n+8d\le5h+8$。

## 复验

在仓库根目录运行

```sh
(cd lean && lake build +Budget.Affine +Budget.TwoTwo +Budget.Three)
python3 -B supplements/affine/check_affine.py
```

[Affine.lean](../../lean/Budget/Affine.lean) 证明一般界，并由内核归约核验高度引理的全部 138 个有限情形。[TwoTwo.lean](../../lean/Budget/TwoTwo.lean) 证明两坏公式，直接检查 $n=10,13$ 的具体检测树。引理 4.2 中更一般的构造在论文中证明。[Python 脚本](check_affine.py) 可独立复验有限递推及整数比较，Lean 证明不依赖该脚本。
