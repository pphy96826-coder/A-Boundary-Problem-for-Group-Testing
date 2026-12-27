# 十四个独立三元组首次让三项池优于二项池

**pphy96826-coder** · [英文论文](rectangles.pdf) · [LaTeX](rectangles.tex) · [English](README.md) · [项目首页](../../README.zh-CN.md)

给定 $r$ 个互不相交的三元组，**每组恰有一坏**。每次自适应检测报告所选池中是否有坏项。若用 $r$ 个三值变量表示各组坏项的位置，则阴性结果等价于整个向量落在一个笛卡尔积内。

记每池至多含 $q$ 项时的最优最坏检测次数为 $L_q(r)$，池大小不限时记为 $L_\infty(r)$。有

$$
L_\infty(r)=L_3(r)=\lceil23r/14\rceil\qquad(0\le r\le18).
$$

由[只用单项和二项检测的结果](../terminal/terminal.pdf)，对任意 $r$ 均有 $L_2(r)=\lceil5r/3\rceil$。当 $r=14$ 时，将每池上限从两项提至三项，最优次数从 24 降到 23。一般地，每十四组分成一块可得上界 $L_3(r)\le\lceil23r/14\rceil$。此结果使用了每组恰有一坏的先验，不能直接套用于只知 $3r$ 项中恰有 $r$ 坏的原问题。

## 复验

在本目录运行以下两条命令。需要 Python 3.10 或更新版本，仅使用标准库。

```sh
python3 -B lower.py
python3 -B upper.py
```

[lower.py](lower.py) 对至多十八组的情形验证了 198 个非平凡不可行状态及 524 个分支划分。[upper.py](upper.py) 读取 [pools.txt](pools.txt) 中的 511 条记录，核对覆盖全部 $3^{14}=4{,}782{,}969$ 个输入的构造。两项计算彼此独立，细节见[构造与复验说明](VERIFICATION.md)。这部分使用论文证明和 Python 复验，未提供 Lean 证书。

## 混合组

若 $k$ 组各有五项，另有 $m-2k$ 组各有三项，各组恰有一坏，$0\le2k\le m\le18$，则下界为 $\lceil23m/14\rceil-k$，在 $k\le2$ 时取等。执行 `python3 -B table.py` 可验证文中的十行表及全部 100 组参数。另见[四项组和五项组](../quinary)。
