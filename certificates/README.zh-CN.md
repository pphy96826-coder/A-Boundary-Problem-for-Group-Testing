# 27 项中恰有 9 坏，恰需 25 次自适应 OR 检测

设 M(n,d) 为已知恰有 d 坏、无噪声、可自适应选择任意非空子集、零错误找出全部坏项的最小最坏检测次数。本包验证 M(27,9)=25，M(27,10)=26，并给出对每个 d≥9 都适用的 M(3d,d)≤3d−2 构造。逐项检测最坏用 n−1 次。结论反驳 Hu、Hwang、Wang 1981 年的有限规模猜想。不能据此判断渐近阈值是否严格高于三分之一。

## 最短复验

解压后在本目录运行，使用 Python 3.10 或更高版本的标准库。

    python3 short_check.py
    python3 audit_lower.py

第一个命令只读取 tree27.bin.gz，直接枚举 4,686,825 个九元集，验证树高为 25。它和这棵树已经足以否定原猜想。第二个命令只读 lower27.txt，复核 596 行下界证明，得到 M(27,9)≥25 和 M(27,10)≥26。证明与表格格式见 [中文论文](../paper/zh.pdf)。文件指纹见仓库根目录的 SHA256SUMS。

## 其他入口

    python3 run_checks.py
    bash run_cpp.sh
    python3 verify_lower.py
    bash generate/build.sh verify_boundary.cpp -o verify_boundary
    ./verify_boundary
    python3 play.py 9 16 17 18 19 20 21 22 23 25
    python3 play.py 9 --manual
    python3 play.py 40 --random 17

- run_checks.py 核验全部 10 棵树并打印深度分布与解压后 SHA-256。其验证器使用按位枚举。short_check.py 使用 itertools.combinations。
- run_cpp.sh 需要 Bash、gzip 和支持 C++17 的编译器。程序先解析决策树，再逐个执行所有输入，检查不同输入是否落在不同的叶子上。若只检查反例，也可用以下命令。

      c++ -O2 -std=c++17 independent.cpp -o independent
      gzip -dc tree27.bin.gz | ./independent

- verify_boundary.cpp 排除 14 个预算，包括 M(23,7)≥21，由此推出 27 是猜想区间内首个失效规模。说明见 BOUNDARY.md。
- verify_lower.py 不读下界表，从头搜索排除五个预算。说明见 lower-note.md。
- play.py 的第一个位置参数是坏数 d。默认样本数 n=3d，用 -n 可另指定 n，支持 n−d≥17。手动模式中只输入每次 OR 的结果。模拟时按编号指定坏项，或用 --random 和整数种子随机抽取。程序不查询任何未给出的信息。它调用一般构造，和剪去确定答案的完整树可能有个别无关查询差异。

## 文件格式与重建

树为 gzip 压缩的前序序列，解压后每个节点占四字节，按小端读取无符号整数。0 为叶子，否则检测掩码中所有置位的项，最低位为 1 号。先写阴性子树，再写阳性子树。叶子的输出由唯一路由到该叶的坏集确定。K2.bin.gz 额外指定掩码 7 和 56 均呈阳性，其他树均无先验阳性池。tree26.bin.gz 和 tree27.bin.gz 分别代表 (26,8) 与 (27,9)，seed/ 中第 d 棵树代表 (18+d,d)。

    bash generate/rebuild.sh

这条可选命令在临时目录重建证书并逐字节比较解压内容。构造器需要小端机器、C++17 的 GCC 或 Clang 和默认启用的断言。不同标准库对并列的查询可能使用不同次序，产生不同的有效树。此时应直接检查树。搜索中的剪枝、优先顺序、资源限制不参与上界或下界验证，搜索失败也不构成下界。论文源文件位于 ../paper/zh/，中文稿用 XeLaTeX、ctex 和 Fandol 字体。

## 文献

原猜想见 [Hu, Hwang & Wang, 1981](https://doi.org/10.1137/0602011)，等价猜想与阳性对压缩见 [Leu, 2008](https://doi.org/10.1017/S1446181108000175)。[NickPlaysCrypto](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/933) 已发布反例，[Spergel](https://doi.org/10.5281/zenodo.25612611) 已报告精确值和无穷推广，[Yolanda101](https://github.com/Yolanda101/minimax-group-testing) 已报告较小规模的下界。此处提供复验材料，没有经过期刊同行评审。
