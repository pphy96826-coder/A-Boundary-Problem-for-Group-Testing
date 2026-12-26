# 27 项问题的下界

在含 `lakefile.toml` 的目录中，用 Lean 4.33.1 执行 `lake build +Lower`。只需 Lean 自带的标准库。导入 `Lower` 后可检查三个原始位掩码模型中的定理。

```lean
import Lower
#check HHW.Lower.notSolvable_27_9_24
#check HHW.Lower.notSolvable_27_10_25
#check HHW.Lower.notSolvable_26_8_22
#print axioms HHW.Lower.notSolvable_27_9_24
#print axioms HHW.Lower.notSolvable_27_10_25
#print axioms HHW.Lower.notSolvable_26_8_22
```

执行 `lake build +Lower.Audit` 可检查上述结论和公理依赖，同时验证错误重标号、无效引用和非孤立阳性对等反例会被拒绝。

## 证明路线

1. `Bridge.lean` 从任意满足 `HHW.Solvable` 的位掩码决策树构造同高的列表决策树。候选是互异标签的列表，顺序任意，叶子只要求候选可由排列互换。
2. `Count.lean` 用帕斯卡递推和容斥计算满足所有阳性池的候选数，并证明高度为 \(h\) 的树至多区分 \(2^h\) 个候选。`Pair.lean` 证明去掉已知坏项不增加高度，压缩孤立阳性对可少用一次检测。
3. `Root.lean` 与 `Symmetry.lean` 证明只需考虑每个池隶属等价类都取最小若干标签的首测。叶子也允许添加空查询。因此无须另行假设首测有信息。
4. `Data.lean` 给出 696 条断言，含来自 596 行原始表的断言及 100 条直接由容量排除的辅助断言。1,731 个分支见证都指向先前的断言。`Expand.lean` 和 `Witness.lean` 按相反方向还原压缩步骤，并验证项的重标号是单射、旧阳性条件均得到满足。
5. `KernelCover.lean` 把规范首测划分为若干区间。每个区间一次排除所有满足 \(L\subseteq Q\subseteq H\) 的查询。若较小集合的阳性支过难，所有超集都过难。若较大集合的阴性支过难，所有子集都过难。`KernelChecker.lean` 把这些排除理由与先前断言串联。
6. `KernelProof.lean` 将同一张表分为 89 块，逐块使用 `decide +kernel`。各块的前提由上一块的结论给出，首块从空历史出发。`Lower.lean` 最后检查三个目标都在完整历史中。

## 如何读数据

一行由断言和见证列表组成。断言为 `⟨n,d,h,pools⟩`，标签从 0 开始。见证为 `⟨positive,query,back,cuts,labels⟩`。

- `positive` 为真时排除命中 `query` 的分支，为假时排除避开它的分支。
- `back = 0` 引用上一条断言，增大一就再向前一条。
- `cuts` 按列表顺序还原压缩。0 添加已知坏项，\(b+1\) 添加与标签 \(b\) 配对的新项。
- `labels` 的第 \(i\) 个五位字段是还原后标签 \(i\) 对应的原标签，最低五位表示标签 0。

内核计算使用稀疏位掩码，每个标签占一个六位字段。每个已选标签贡献 \(64^i\)，模 63 后贡献 1。集合大小至多 27，故余数恰为集合大小。`KernelPack.lean` 证明这个等式，`KernelTable.lean` 对 308 个二项式表项逐一验证，`KernelCount.lean` 证明位掩码容斥与普通列表计数相等。`KernelSpecial.lean` 展开至多五个阳性池的递归，并证明结果不变。
