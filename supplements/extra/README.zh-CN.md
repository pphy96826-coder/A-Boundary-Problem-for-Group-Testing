# 比坏项数多一次的大池预算，以及严格三分之一问题的平方高度判据

**pphy96826-coder** · [英文论文](extra.pdf) · [LaTeX](extra.tex) · [English](README.md) · [项目首页](../../README.zh-CN.md)

在 $n$ 项中恰有 $d$ 坏，采用自适应无噪声 OR 检测。记 $M_b(n,d)$ 为每条可行路径最多允许 $b$ 次大池检测时的最优最坏次数。每测一次至少含三项的池，无论结果阴阳，都消耗一个预算单位。不限预算时记为 $M(n,d)$。

## 正文采用预算 $b=d+1$

当 $d\ge1$ 且 $n\ge128(d+1)^4$ 时，已知[有限边界常数](../critical/critical.pdf)后，定理 1.1 只需 $d$ 次向下取整的整数除法即可判定 $M_{d+1}(n,d)\le h$ 是否成立。第 5 节给出平移规律和前三个坏项数的显式公式。例如，$n\ge624$ 时有 $M_3(n,2)=\lceil(3n+43)/13\rceil$。

## 附录采用预算 $b=d$

不限预算时，对所有 $1\le i<n<3i$ 均有 $M(n,i)=n-1$，**当且仅当**对所有 $d\ge1$ 均有

$$
M_d(2d^2+3d+4,d)=(d+1)^2.
$$

也可将“对所有 $d\ge1$”换成“对无穷多个正整数 $d$”，等价性仍成立。严格区间问题本身仍待解决。

另一族稀疏实例给出逐点判据。对 $d\ge9$，令 $L_d=2d^2+3d+12$、$H_d=(d+1)^2+4$。则 $M_d(L_d,d)\le H_d$，且

$$
M_d(L_d,d)<H_d
\quad\Longleftrightarrow\quad M_{d-1}(3d-1,d)\le3d-3.
$$

右端仍有 **$d-1$ 次大池预算**。左端若严格小于 $H_d$，则不限预算时也能在 $(3d-1,d)$ 处节省检测。若恰等于 $H_d$，则对所有满足 $1\le i<n<3i$ 且 $n\le3\lfloor d/3\rfloor+7$ 的实例，不限预算时逐一检测最优。

## 复验

在仓库根目录运行 `(cd lean && lake build +Budget.Extra +Budget.ExtraSquarePoint)`。Lean 覆盖[整数判据](../../lean/Budget/ExtraExact.lean)、[平移规律](../../lean/Budget/ExtraPeriod.lean)、[小坏项数公式](../../lean/Budget/ExtraFew.lean)、[全局等价式](../../lean/Budget/ExtraSquare.lean)与[逐点判据](../../lean/Budget/ExtraSquarePoint.lean)。

## 如何从前一层恢复阈值

对任意 $n>d\ge0$，下式同时成立的充要条件是 $w\ge4$。这里的 $M$ 允许任意池大小和次数。

$$
d_\ast(n+w+1)\le d+1 \ \Longleftrightarrow\ M(n+w,d)-M(n,d)\ge w-1.
$$

所有较短间隔都在 $n=30-w,d=9$ 失效。此时 $d_\ast(31)=11$，而从 27 到 30 项的四个最优值依次为 25、26、26、27。见[差分公式](../../lean/Budget/ExtraWindow.lean)和[最短间隔](../../lean/Beyond/Window.lean)。有限额的版本还可仅检查[三角数处的局部增量](../../lean/Budget/ExtraTriangle.lean)。
