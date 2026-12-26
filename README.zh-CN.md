# 已知坏样本总数的组检测边界问题

**pphy96826-coder** · [中文论文](paper/zh.pdf) · [英文主文](paper/main.pdf) · [English](README.md) · [Lean 证明](lean/README.zh-CN.md) · [原始证书](certificates/README.zh-CN.md)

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
| $2\le n\le26$ 时 $d_\ast(n)=\lceil n/3\rceil$，$27\le n\le37$ 时 $d_\ast(n)=\lfloor n/3\rfloor+1$ | [Lean 扩展表](lean/Further.lean) |
| $M(34,11)=32$、$B(12)=35$，并得到首次严格反例若存在必须满足的条件 | [Lean 内核证书](lean/Scale.lean)和[分类推论](lean/Further.lean) |
| $M(37,12)=35$、$B(13)=38$，从而把阈值公式推至 $n=40$ | [独立 C++ 和 Python 复验](supplements/finite/README.zh-CN.md)，含早期验证程序的勘误 |
| 若 $d<n$，坏数只知属于 $d,d-2,d-4,\ldots$ 时与恰有 $d$ 坏的最优高度相同。还给出只剩两个好项时的图判据 | [补充论文](supplements/layers/layers.pdf)和 [Lean 入口](supplements/layers) |
| $(26,8)$ 和 $(27,9)$ 的每个最优策略都须有至少一个检测池含四项或更多。两者都可仅有一个四项检测节点，其余池最多三项 | [池大小短文](supplements/width/width.pdf)和 [C++ 核验](supplements/width) |

所有 $n\ge27$ 均有 $d_\ast(n)\ge\lfloor n/3\rfloor+1$。这个下界是否总取等号，等价于是否有无穷多个 $t$ 满足 $M(3t-2,t-1)>3t-5$。该问题以及阈值比例的渐近极限仍未由这些结果判定。

## 从仓库根目录复验

仅用 Python 3.10 或更新版本的标准库，即可核验 27 项问题的两条边界。

```sh
python3 certificates/short_check.py
python3 certificates/audit_lower.py
```

第一条穷举 4,686,825 种输入，检查所给树。第二条核验覆盖任意首测的 596 行下界表。运行 `bash verify.sh check` 还会检查较小参数的 3,804 行证书，重新生成并逐字节比对 16 个 Lean 文件。

运行 `bash verify.sh finite` 可另行复验 37 项下界，需要 C++17。该计算将阈值判据扩至 40 项。Lean 单独给出的阈值判据范围为 37 项。

已安装 Lean 4.33.1 时，可只用自带标准库验证正式证明。

```sh
cd lean
lake build +Research +Audit
```

主定理的公理依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。搜索器、原始树文件、Python 和 C++ 均不参与 Lean 构建。补充材料另有独立核验程序。

## 已有工作

原问题见 [Hu、Hwang 和 Wang（1981）](https://doi.org/10.1137/0602011)，等价猜想见 [Leu（2008）](https://doi.org/10.1017/S1446181108000175)。[NickPlaysCrypto](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/933) 已于 2026 年 12 月 15 日公开 27 项反例。[Spergel 的预印本](https://doi.org/10.5281/zenodo.25612611) 已报告精确值及无穷推广。[Yolanda101](https://github.com/Yolanda101/minimax-group-testing) 和 [Jung](https://doi.org/10.5281/zenodo.25531922) 报告了较小规模的结果。渐近范围另见 [Wu 和 Peng](https://doi.org/10.5281/zenodo.25121706)。

本仓库集中给出上下界、最小性和传播定理的 Lean 形式化证明及扩展计算。研究与写作使用了人工智能辅助。论文尚未经期刊同行评审。
