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

在 **$d\le16$ 或 $n\le49$** 的范围内，准确判据为

$$
 M(n,d)=n-1\quad\Longleftrightarrow\quad
 \begin{cases}
 n\le3d & (n\le26),\\
 n<3d & (n\ge27).
 \end{cases}
$$

因此 $2\le n\le26$ 时，$d_\ast(n)=\lceil n/3\rceil$。在 $27\le n\le49$ 时，$d_\ast(n)=\lfloor n/3\rfloor+1$。例如 $d_\ast(27)=10$。后一表达式对所有 $n\ge27$ 都是下界。

**证明范围**　[无附加假设的 Lean 证明](lean/Beyond/Fifteen.lean)覆盖 $d\le15$ 或 $n\le46$。[两套程序](supplements/range49/README.zh-CN.md)分别从原始问题证明 $M(46,15)>43$，配对策略给出上界 44。[Lean 推论](supplements/range49/Range.lean)以这条数值下界为前提，推出 $B(16)=47$ 和 49 项内的逐测判据。

**尚未解决的问题**是严格区 $n<3d$ 是否始终逐测最优。首个严格反例若存在，至少有 50 项、17 坏。若 $M(49,16)=46$，则 $d_\ast(50)=18$。若 $M(49,16)=47$，则 $d_\ast(50)=17$。[单阳性池判据](supplements/single)和[差分判据](supplements/extra/README.zh-CN.md)给出了等价表述。等号线上能省一次仍不足以决定渐近阈值。

## 结论与验证入口

| 结论 | 证明与证书 |
|---|---|
| $M(26,8)=23$、$M(27,9)=25$、$M(27,10)=26$ | [Lean 与布尔树](lean/HHW.lean)、[可执行证书](certificates/README.zh-CN.md) |
| 首个失效规模和 $n=3d$ 全部参数 | [Complete](lean/Complete.lean) |
| $M(37,12)=35$、$M(40,13)=38$、$M(43,14)=41$ | [37 项](lean/Scale37.lean)、[40 项](lean/Scale40.lean)、[43 项](lean/Scale43.lean)和[独立程序](supplements/finite/README.zh-CN.md) |
| $M(46,15)=44$、$M(47,16)=46$ | [英文论文](supplements/range49/range49.pdf)、[中文证明](supplements/range49/README.zh-CN.md)和[独立复验](supplements/range49/AUDIT46.zh-CN.md) |
| 33 至 35 项十坏时恰需 30 测，36 至 38 项十一坏时恰需 33 测 | [已知阳性三元池与最优树的开头限制](supplements/stretch/README.md#中文摘要) |
| $d\ge9$ 时，$3d$ 项上节省一次，每条路径所需的大池总额度最少为九次 | [定理](lean/Beyond/Allowance.lean)和 [12,209 行下界证书](lean/Budget/Eight.lean) |
| $d\ge10$ 时，$3d$ 项上节省一次所需的最小池上限恰为三项 | [最小池上限](lean/Budget/TripleRange.lean)和[两套树](supplements/width/triples) |
| $n>d\ge8$ 时，$M(n,d)\le\min\{n-1,2d+\lfloor n/3\rfloor-1\}$ | [统一构造](supplements/shift)和 [Lean 证明](lean/Beyond/Tail.lean) |
| $n\ge3d+4$ 时，仅在 $n=3d+5$ 且 $2\le d\le7$ 这六点，单项和二项池就能达到无限制最优值 | [六个例外](lean/Beyond/Tail.lean) |
| 八坏且至多 35 项、九坏且至多 32 项的全部精确值 | [公式](lean/Beyond/Flats.lean)和[八坏独立复验](supplements/odd) |

大池指至少三项的池。[论文目录](paper/README.md)区分无限制检测、资源限制和额外先验。大池总额度与只计算大池阳性的额度是两种不同限制。[每次必须恰测两项](supplements/exactpairs)是另一个模型。某些附加结论把有限排除写作 Lean 的显式前提，另由独立程序核验。请查阅[验证说明](lean/README.zh-CN.md)及定理类型。

## 从仓库根目录复验

只核验 27 项反例可用 Python 3.10 或更新版本的标准库。核验完整性可使用第二条命令。

```sh
bash verify.sh quick
shasum -a 256 -c SHA256SUMS
```

Lean 使用 4.33.1 及自带标准库。可先运行 `(cd lean && lake build +HHW +Complete)` 核验核心结论。完整编译包含大型有限证书，可能需要数小时。设置 `LEAN_NUM_THREADS=1` 可降低并发。其余复验使用 Bash、启用断言的 Python 3.10 或更新版本、gzip 和支持 128 位整数的 C++17 编译器。三项池下界需 C++20。编译论文需 TeX Live、XeLaTeX、ctex 和 Fandol。

| 命令 | 用途 |
|---|---|
| `bash verify.sh quick` | 枚举 27 项树的 4,686,825 种输入并核验匹配下界 |
| `bash verify.sh lean` | 从源码编译完整 Lean 证明并输出公理依赖 |
| `bash verify.sh replay` | 编译后以全新环境复核证明项 |
| `bash verify.sh finite` | 独立核验 37、40、43 项下界 |
| `bash verify.sh range49` | 两套程序从原始问题复验 46 项下界 |
| `bash verify.sh stretch` | 核验 36 个下界，得到含先验阳性三元池在内的 108 个精确值 |
| `bash verify.sh supplement-lean` | 验证 49 项推论、39 个无附加前提的精确值和三重匹配引理 |
| `bash verify.sh check` | 快速核验、Python 独立复核、生成器检查和补篇计算 |
| `bash verify.sh trees` | 用 Python 和 C++ 复核原始十棵树 |
| `bash verify.sh odd` | 核验八坏时的三组连续精确值 |
| `bash verify.sh shift` | 核验统一上界的 53 棵树 |
| `bash verify.sh budget` | 核验两种大池策略和有限下界 |
| `bash verify.sh independent` | 独立重放大池证书和同一路径的下界 |
| `bash verify.sh schedule` | 核验大池的顺序及计价 |
| `bash verify.sh triples` | 核验两套三项池策略及其向 30 项的扩展 |
| `bash verify.sh triple-lower` | 排除 29 项 9 坏、26 测内只用十次三项池的方案 |
| `bash verify.sh triple-positive` | 排除同等条件下只需九次三项池阳性的方案 |
| `bash verify.sh papers` | 重编全部论文，装有 Poppler 时逐页比较渲染结果 |

[早期未发布检查器的修正说明](supplements/finite/README.zh-CN.md)记录了曾被撤回的计算。Lean 从证明项独立核验全部依赖。

## 已有工作


原问题见 [Hu、Hwang 和 Wang（1981）](https://doi.org/10.1137/0602011)，等价猜想见 [Leu（2008）](https://doi.org/10.1017/S1446181108000175)。[NickPlaysCrypto](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/933) 已于 2026 年 12 月 15 日公开 27 项反例。[Spergel 的预印本](https://doi.org/10.5281/zenodo.25612611) 已报告精确值及无穷推广。[Yolanda101](https://github.com/Yolanda101/minimax-group-testing) 和 [Jung](https://doi.org/10.5281/zenodo.25531922) 报告了较小规模的结果。渐近范围另见 [Wu 和 Peng](https://doi.org/10.5281/zenodo.25121706)。

本仓库集中给出上下界、最小性和传播定理的 Lean 形式化证明及扩展计算。研究与写作使用了人工智能辅助。论文尚未经期刊同行评审。
