# 已知坏样本数的自适应 OR 组检测

本包使用 Lean 4.33.1 和自带标准库。所有有限证书都写成 Lean 源码。无需原始树、Python、C++、Mathlib 或第三方库。安装好对应工具链后可离线复验。

## 从源码核验

解压，在含有 `lakefile.toml` 的目录中运行

```sh
lake build +CoreProof
lake build
lake build +Complete
lake build +Research +Audit
```

第一条验证反例及其无穷推广，第二条补上 27 项问题的精确值和阈值。第三条核验完整的对角线分类和反例最小性。第四条再核验扩展表与检查器测试。只执行最后一条即可完成上述所有检查。若要限制并发，可在终端先执行 `export LEAN_NUM_THREADS=1`。计算量较大，部分模块会有一段时间没有输出。

在构建完成后，还可以在空环境重放主模块及其依赖的证明

```sh
lake env leanchecker --fresh -v Research
```

`leanchecker` 使用同一个 Lean 内核。它额外检查编译后保存的证明项能否在新环境中重放。证明可信性不依赖所用的树搜索程序。

## 精确命题

模型为预知恰有 d 个坏样本。每个检测池是样本的任意非空子集，若且唯若含坏样本就返回阳性。允许完全自适应，要求对所有输入准确识别全部坏样本，代价取最坏路径上的检测数。逐测允许根据总数推知最后一项，最多用 n−1 次。

| Lean 定理 | 数学含义 |
|---|---|
| `HHW.exact26` | M(26,8) = 23 |
| `HHW.exact27` | M(27,9) = 25 |
| `HHW.exact27_10` | M(27,10) = 26 |
| `HHW.threshold27` | 对 1 ≤ d < 27，逐测最优当且仅当 d ≥ 10 |
| `HHW.refute_finite_third` | n ≤ 3d 时逐测总是最优这一命题为假 |
| `HHW.trees` | 对每个 d ≥ 9，存在合法自适应 OR 树，能在 3d−2 次内识别 3d 项中所有 d 个坏项 |
| `HHW.threshold_lower` | n ≥ 27 时，逐测最优的最小正坏数至少为 ⌊n/3⌋+1 |
| `HHW.general_upper` | n−d ≥ 17 时，M(n,d) ≤ min(n−1, ⌈(n−d)/2⌉+2d−2) |
| `HHW.next_last` | 若 B(d) 为最后一个逐测最优的规模，则 B(d+1)=B(d)+2+[M(B(d)+2,d)=B(d)] |
| `HHW.dStar_through_46` | 27 ≤ n ≤ 46 时，d*(n) = ⌊n/3⌋+1 |
| `HHW.first_strict_failure_after` 与 `HHW.B_fifteen` | 若 n < 3d 时也有反例，最早一个必为 (3t+2,t+1)，且 t ≥ 15 |
| `HHW.through_fifteen_or_46` | 所有 n ≤ 46 或 d ≤ 15 的逐测最优充要条件 |
| `HHW.Budget.least_budget_diagonal` | d ≥ 9 时，从 n = 3d 省一次检测的最小大池总额度为 9 |
| `HHW.Budget.total_even_iff` | n ≥ 3d 且好项数为偶数时，任意总额度能否改进配对方案的充要条件 |
| `HHW.Budget.WidthEven.pair_optimal_iff` | 上述范围内配对方案只在十五个参数点达到无限制最优 |
| `HHW.Budget.least_width_diagonal` | d ≥ 10、n = 3d 时，省一次检测所需的最小池上限为 3 |
| `HHW.Budget.width_diagonal` | 对角线上要省一次，d = 9 时最小池上限为四，所有 d ≥ 10 时为三 |
| `HHW.Budget.WidthSparse.joint_eight` 与 `ninth` | 三项池上限下，d ≤ 8 含两种额度、d = 9 不限额度的全部公式 |
| `HHW.Budget.cutoff_fourteen` | 大池总额度 b ≤ 14 且小于坏数的全域公式 |
| `HHW.Budget.WidthSparse.joint_seven` | d ≤ 7、单池至多三项、给定两类次数限制时的精确代价 |
| `HHW.Budget.Square.strict_cofinal` | 严格区整体命题与稀疏问题在任意大参数下的平方高度等价 |
| `HHW.Budget.Square.point_iff` | 固定 d ≥ 9 时，n = 2d²+3d+12、额度 d 与 n = 3d−1、额度 d−1 的精确对应 |
| `HHW.Budget.shrink_to_goods` 与 `HHW.Budget.WidthSharp.gap_iff` | 任意先验、g 个好项时，单池上限 max(1,g−1) 足够，某些阳性对记录确实需要这一上限 |
| `HHW.TwoPeel.grow_iff`、`HHW.TwoClique.exact_height` | 两好项问题的删点判据，以及用来证明计算复杂度的确切高度 |
| `HHW.Star.shifted_cross` | 首个严格反例对应的降阶树在第三测至多两项时的结构 |
| `HHW.Budget.Equal.Three.three_tree_iff` | 恰有三个坏项且至多用三次大池时的全域公式 |
| `HHW.Window.length_iff` | 利用前一层的差分判定阈值，对所有参数成立的充要条件为间隔至少四项 |
| `HHW.Budget.Square.strict_triangle` | 用三角数处的局部差分判定严格区整体命题 |
| `HHW.Budget.PairTail.uniform` 与 `six_iff` | d ≥ 8 的统一上界，以及 n ≥ 3d+4 时仅六个参数点可由单项与二项检测达到无限制最优 |
| `HHW.eight_through_35` 与 `HHW.nine_through_32` | 坏数为 8 且 n ≤ 35 或坏数为 9 且 n ≤ 32 的全部最优值 |
| `HHW.ExactPairs.graph_exact_iff` 与 `linear_gap_32` | 必须恰测两项时终端图下界的充要条件及两种下界的线性差距 |
| `HHW.ExactPairs.through_96` | 每池必须恰有两项，g ≥ 2，n ≤ 96 的精确最优值 |
| `HHW.Synchronization.common_iff` | 上闭先验下，d < n 时，恰 d 层的最优高度等于在所有较小层及本层上至多留下一个未定项所需的最优高度 |
| `HHW.ParityChoice.optimize` | 固定好项数时，选择最佳的奇偶计数起点 |
| `HHW.fifteen_positive` | 严格反例的每棵改进树都存在一条真实路径，至少有 2d 次阳性、d 次非单项阳性、15 次至少三项的阳性 |
| `HHW.Single.strict_tail_iff`、`HHW.Single.continue_large` | 由给定阳性池的代价判定后继边界是否继续增加三项 |
| `HHW.Budget.Last.one_change` | 每条路径多一次大池额度，逐测边界最多缩小一项 |
| `HHW.Budget.capped_region` | 单池最多五项且每条路径至多九次大池、单池最多四项且每条路径至多十次大池，两组限制都给出无穷范围的改进树 |
| `HHW.Budget.Equal.critical_tree_iff` | 大池次数额度等于坏项数时，样本总数足够大的精确公式 |
| `HHW.ThreeExact.individual_iff` | 任意先验信息、恰有三个好项时，逐测高度最优的递归充要条件 |
| `HHW.Budget.exact_formula` | 每条路径最多 b 次测至少三项时，若 d>b，则由 d=b+1 处的逐测边界确定全部最优值 |
| `HHW.Budget.strict_iff` | 无条件严格猜想等价于逐个排除在 (3b+2,b+1) 有上述额度时高度为 3b 的策略 |
| `HHW.ExactPairs.conjecture_iff`、`HHW.ExactPairs.smallest` | 每次必须恰测两个不同原始样本时，判定 Cariolaro、Shen 和 Zhang 的猜想 4.4，最小反例为 (11,4) |
| `HHW.PairGraph.individual_iff`、`HHW.Hypergraph.individual_iff` | 已知阳性池时逐测高度最优的判据 |
| `HHW.Clique.Multi.expansion_iff` | 用至多一个好项的互不相交块替换多个标签后，原树的精确路径代价 |
| `HHW.TwoGood.individual_iff` | 仅两个好项时，逐测高度最优的充要条件为可能好对图的补图至少有三个连通分量 |

`Leu.lean` 还证明了 M(3d+2,d)=3d 恰在 1≤d≤7 时成立，以及阈值增量为 2 时三个等价条件的推广。

这些有限结果和无穷上界均不判定阈值比例的渐近极限。

## 证明结构

1. `Model.lean` 定义 `Solvable n d h`。它表示存在高度至多 h 的策略。`Concrete.lean` 将掩码与布尔向量双向对应，证明与合法 OR 决策树的等价性。`Basic.lean` 中 `Exact n d h` 要求高度 h 可达，所有更小高度均不可达。`HHW.exact27_concrete` 直接给出布尔树表述的上下界。
2. `Upper/Program.lean` 用归纳证明策略证书检查器的可靠性。`Upper/Rules.lean` 验证普通分支、固定坏项和阳性对归约。`Upper/Leaf.lean` 排除每个候选答案以外的可能输入。`Upper/Cheap.lean` 处理可以直接逐测或配对的子树。
3. `Upper/Proof` 包含 474 个策略片段，`Upper/Certified.lean` 用 623 步将其拼成 26 项上界。组合规则允许用一棵较难子树覆盖两个答案，因此所证结论是存在有效策略。二进制原始树可用独立脚本逐节点核验。
4. `Monotone.lean` 与 `BoundaryRule.lean` 证明两种参数的单调性、降阶引理、精确递推、阈值存在唯一性。`CoreProof.lean` 给出反例和推广。
5. `Lower` 对任意首测进行排除，利用容斥、对称性和阳性对压缩。下界不限制池大小或查询顺序。`Lower/KernelProof.lean` 在 Lean 内核中分块检查 696 条断言和 1731 条引用。`HHW.lean` 将上下界合并。
6. `Complete.lean` 用 `Boundary/Rows` 的 3,804 条断言和 13,865 条见证解除 `TwoFacts` 中的额外前提。由此证明恰好三分之一的精确分类及失败的最小性。`Triple.lean` 给出指定三元组问题的两个精确值。
7. `Extension.lean` 用 `Longer.Ten` 排除 28 项恰有 9 坏时 25 次的策略，从而得到 B(10)=29，进而求出 2 到 31 项的全部阈值。`Next.lean` 还证明 B(11)=32 和 32 到 34 项的阈值。另证全体 n≥27 的严格版本等价于无穷多个有限下界成立，尚无这些下界的统一证明。
8. `Scale.lean` 由 966 条断言和 5,218 条见证排除 34 项中 11 坏时 31 次的策略。`Further.lean` 据此推出 B(12)=35 及 d≤12 或 n≤37 的完整判据。
9. `Synchronization.lean`、`ParityChoice.lean`、`ParityMax.lean`、`ParityGraph.lean` 和 `TwoGood.lean` 分别给出共同决策树、最优层选择、奇偶计数最大性的条件、严格改进实例与两个好项的图判据。
10. `Scale37.lean` 在 4,958 条断言中复用 996 条旧结论，排除 37 项中 12 坏时 34 次的策略。分栏计数由 `Scale37/Range.lean` 的 48 位栏实现。`Beyond/Thirteen.lean` 推出 B(13)=38 以及 d≤13 或 n≤40 的判据。
11. `Scale40.lean` 用 5,143 行证书处理 (40,13)，推出 B(14)=41。`Scale43.lean` 用 14,655 行证书处理 (43,14)，其中 3,852 行使用加权终端，推出 B(15)=44。
12. `Budget/Eight.lean` 的 12,209 行证书证明 (26,8) 只给八次大池总额度无法在 23 测内完成。配合 `Budget.nine26`，`Beyond/Allowance.lean` 解除原先的总额度前提。见[中文说明](Budget/Eight.zh-CN.md)和独立核验命令 `python3 -B budget_eight_audit.py`。
13. `Budget/WidthThree.lean` 中的 `no_width_three` 由 [22,107 行证书](Budget/WidthThree.zh-CN.md)证明，另可用 `python3 -B width_three_audit.py` 核验。借此 `Beyond/FullWidth.lean` 关闭了 (26,8) 的池上限三这一前提。单池上限、大池总额度、大池阳性额度分别限制每池大小、每条路径中至少三项的检测次数、其中结果为阳性的次数。只限制阳性时的八次下界、29 项时对三项池次数的附加排除以及池上限为四时的若干排除仍以显式前提出现，另有 C++ 计算。用 `#check` 查看前提，单看公理表无法区分有条件结论。
14. `Budget/PairOptimal.lean` 对应每池必须恰含两个原始样本的模型。`Budget/RainbowNearFormula.lean` 给出 g ≥ 2 时覆盖 g ≤ 23、d ≤ 3g 或 n ≤ 96 的公式。手稿中更大范围的纸笔证明及其他复杂度推论需按文中的核验范围阅读。

`#print axioms` 对主结论只应列出 Lean 的标准公理 `propext`、`Classical.choice`、`Quot.sound`。所有具体的布尔归约均由内核检查，主证明没有原生计算公理、自定义公理或跳过的证明。

可选交叉检验使用 Python 3.10 或以上版本。`python3 boundary_audit.py` 解码和复核小规模证书，附加 `--row 3684` 查看关键的 (23,7) 行。运行 `python3 longer_audit.py` 另可核验 28 和 31 项的证书，[说明见此](Longer/README.zh-CN.md)。若相邻目录有原始文件，还可执行 `python3 tools/compare.py` 从 26 项树和下界表重新生成 16 个源码文件并比对。也可用 `--certificates 路径` 指定证书目录。
