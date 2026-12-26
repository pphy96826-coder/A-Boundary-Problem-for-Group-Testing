# 已知坏样本总数的组检测边界问题

**pphy96826-coder** · [中文论文](paper/zh.pdf) · [论文目录](paper/README.md) · [英文主文](paper/main.pdf) · [English](README.md) · [Lean 证明](lean/README.zh-CN.md) · [原始证书](certificates/README.zh-CN.md)

**27 项中恰有 9 坏时，最坏情形恰需 25 次检测。** 逐一检测最坏需要 26 次。这是 Hu–Hwang–Wang 猜想中最小的反例。对每个正整数 $d$，恰好三分之一为坏时的完整答案是

$$
M(3d,d)=3d-1\quad\Longleftrightarrow\quad d\le8.
$$

这里预知 $n$ 项中恰好有 $d$ 个坏项，且 $1\le d<n$。每次可根据此前结果任选一个非空子集，检测其中是否至少有一坏。检测无噪声，要求对每种可能输入准确识别全部坏项。$M(n,d)$ 表示所有策略中最小的最坏检测次数，参数顺序为样本总数在前。

## 如何判定逐一检测最优

令 $d_\ast(n)$ 为逐一检测最优的最小正坏数。逐测最优当且仅当 $d\ge d_\ast(n)$。另令 $B(d)$ 为固定坏数时，逐测仍最优的最大样本数。用 $b=B(d)$，有

$$
M(n,d)=n-1\iff n\le B(d),\qquad B(1)=3,\qquad B(d+1)=M(b+2,d)+3.
$$

每步增量只能为 2 或 3。这个[精确递推](lean/Arithmetic.lean)把判定归结为每个坏数的一个子问题。

| 结论 | 复核范围 |
|---|---|
| $M(26,8)=23$、$M(27,9)=25$、$M(27,10)=26$，故 $d_\ast(27)=10$ | [Lean 精确值与布尔树模型](lean/HHW.lean) |
| 对任意 $d\ge9$，$M(3d,d)\le3d-2$ | [Lean 构造与推广](lean/CoreProof.lean) |
| 三分之一对角线的充要条件及 27 的最小性 | [Lean 分类定理](lean/Complete.lean) |
| $M(3d+2,d)=3d$ 当且仅当 $1\le d\le7$，以及阈值增量为 2 的等价条件 | [Lean 推论](lean/Leu.lean) |
| $2\le n\le26$ 时 $d_\ast(n)=\lceil n/3\rceil$，$27\le n\le40$ 时 $d_\ast(n)=\lfloor n/3\rfloor+1$ | [Lean 扩展表](lean/Beyond/Thirteen.lean) |
| $M(37,12)=35$、$B(13)=38$，从而把完整判据推至 $n\le40$ 或 $d\le13$ | [Lean 内核证书](lean/Scale37.lean)与[分类推论](lean/Beyond/Thirteen.lean) |
| $M(40,13)=38$、$M(43,14)=41$，故 $B(14)=41$、$B(15)=44$ | [独立 C++ 与 Python 复核](supplements/finite/README.zh-CN.md)，含早期验证程序勘误 |
| 若 $d<n$，坏数只知属于 $d,d-2,d-4,\ldots$ 时与恰有 $d$ 坏的最优高度相同。还给出只剩两个好项时的图判据 | [补充论文](supplements/layers/layers.pdf)和 [Lean 入口](supplements/layers) |
| $(26,8)$ 和 $(27,9)$ 的每个最优策略都须有至少一个检测池含四项或更多。两者都可仅有一个四项检测节点，其余池最多三项 | [池大小短文](supplements/width/width.pdf)和 [C++ 核验](supplements/width) |

综上，在 **$n\le46$ 或 $d\le15$** 的范围中，对 $1\le d<n$，逐测最优的充要条件是

$$
M(n,d)=n-1\quad\Longleftrightarrow\quad
\begin{cases}
n\le3d & n\le26,\\
n<3d & n\ge27.
\end{cases}
$$

所有 $n\ge27$ 均有 $d_\ast(n)\ge\lfloor n/3\rfloor+1$。这个下界是否总取等号，等价于是否有无穷多个 $t$ 满足 $M(3t-2,t-1)>3t-5$。[给定一个阳性池](supplements/single)的论文还给出了三个局部条件的等价归约。该问题以及阈值比例的渐近极限仍未由这些结果判定。

## 每条路径至少要允许多少次大池检测

称一次检测至少三项为大池检测。**对每个 $d\ge9$，在 $n=3d$ 时，比逐测少一次所需的最低大池额度恰为 9。** 即使只统计大池阳性，最低额度仍为 9。若每池至多四项，在 $(27,9)$ 达到 25 次需要的最低大池总额度为 10。见[证明与中文摘要](supplements/budget)、[Lean 上界](lean/Budget/CapGrowth.lean)及[独立有限检查](supplements/budget/nine)。

每条路径至多允许 $b$ 次大池时，$n>d>b$ 的[全部最优值](lean/Budget/Formula.lean)由 $d=b+1$ 处的一个边界决定。[$b=d$ 的情形](supplements/critical)另有精确公式。无限制时，如果存在 $n<3d$ 却节省检测的策略，则其某条[真实输入路径](lean/Beyond/Thirteen.lean)必须同时有至少 $2d$ 次阳性、$d$ 次非单项阳性、13 次大池阳性。

[论文目录](paper/README.md)还包括[阳性对图](supplements/pairgraph)、[三个好项的充要条件](supplements/threegood)、[多团替换](supplements/blocks)和[不交分组](supplements/terminal)。另一篇讨论[每次恰测两个不同原始样本](supplements/exactpairs)，判定了 Cariolaro、Shen 和 Zhang 的[猜想 4.4](https://arxiv.org/pdf/1407.3631#page=6)。该模型的最小反例为 $(11,4)$，最优为 10 次，原猜想给出 11 次。

## 从仓库根目录复验

仅用 Python 3.10 或更新版本的标准库，即可核验 27 项问题的两条边界。

```sh
python3 certificates/short_check.py
python3 certificates/audit_lower.py
```

第一条穷举 4,686,825 种输入，检查所给树。第二条核验覆盖任意首测的 596 行下界表。运行 `bash verify.sh check` 还会检查较小参数的 3,804 行证书，重新生成并逐字节比对 16 个 Lean 文件。

运行 `bash verify.sh finite` 复核 37、40、43 项下界，需要 C++17。运行 `bash verify.sh budget` 核验大池预算，`bash verify.sh independent` 另作独立回放。运行 `bash verify.sh papers` 可重编论文并在安装 Poppler 后逐页比对。

已安装 Lean 4.33.1 时，可只用自带标准库验证正式证明。

```sh
cd lean
lake build +Research +Audit
```

主定理的公理依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。搜索器、原始树文件、Python 和 C++ 均不参与 Lean 构建。补充材料另有独立核验程序。

## 已有工作

原问题见 [Hu、Hwang 和 Wang（1981）](https://doi.org/10.1137/0602011)，等价猜想见 [Leu（2008）](https://doi.org/10.1017/S1446181108000175)。[NickPlaysCrypto](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/933) 已于 2026 年 12 月 15 日公开 27 项反例。[Spergel 的预印本](https://doi.org/10.5281/zenodo.25612611) 已报告精确值及无穷推广。[Yolanda101](https://github.com/Yolanda101/minimax-group-testing) 和 [Jung](https://doi.org/10.5281/zenodo.25531922) 报告了较小规模的结果。渐近范围另见 [Wu 和 Peng](https://doi.org/10.5281/zenodo.25121706)。

本仓库集中给出上下界、最小性和传播定理的 Lean 形式化证明及扩展计算。研究与写作使用了人工智能辅助。论文尚未经期刊同行评审。
