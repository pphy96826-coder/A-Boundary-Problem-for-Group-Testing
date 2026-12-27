# Nine consecutive exact costs with eight defectives

**pphy96826-coder** · [中文说明](#八坏时的九个精确值) · [Main paper](../../paper/main.pdf)

Here $M(n,d)$ is the minimum worst-case number of adaptive noiseless OR tests on $n$ items known to contain exactly $d$ defectives. There is no cap on pool size or on the number of large tests.

| Population $n$ | $M(n,8)$ | Lower endpoint | Upper endpoint |
|---|---:|---|---|
| 27, 28, 29 | 24 | [27-item proof](first/lower27) | [29-item decision tree](first) |
| 30, 31, 32 | 25 | [30-item proof](second) | [32-item decision tree](second) |
| 33, 34, 35 | 26 | [33-item proof](second) | [Extension of the same tree](second) |

The entries between the endpoints follow by fixing extra items good. At $(29,8)$, singletons and pairs cost 25. The saving to 24 occurs with an odd number of good items. This case lies outside the [even-good classification](../width).

Run `bash verify.sh odd` from the project root. Two C++17 programs partition the candidate families on the supplied trees on all 4,292,145 and 10,518,300 inputs. The lower proofs use C++17 and Python 3.10 or later, including independent checks of the smaller instances. Keep Python assertions enabled. The programs and certificate descriptions in the subdirectories give the reductions and the full format. Each lower witness for a fixed defective label removes that label and decreases both the population and the remaining number of defectives.

For the first row the theorem `HHW.eight_flat` in [Beyond.Odd](../../lean/Beyond/Odd.lean) also gives a Lean proof. Its lower bound uses row 523 of the 31-item proof. Its upper bound uses a strategy on six initial triples with earlier negative branches reduced to the 26-item problem. The formalized tree may replace subtrees of the raw witness. The second row follows in Lean from [the 30-item exclusion](../../lean/Odd30.lean) and [the uniform upper bound](../shift) by `HHW.eight_second`. The last row is `HHW.eight_third`. In fact [Beyond.Flats](../../lean/Beyond/Flats.lean) gives $M(n,8)=\min\{n-1,15+\lfloor n/3\rfloor\}$ for $8<n\le35$. It also proves $M(n,9)=\min\{n-1,17+\lfloor n/3\rfloor\}$ for $9<n\le32$ except at $n=27$, where the value is 25. The result `HHW.Window.thirty` separately gives $M(30,9)=27$ from [a 953-row proof](../../lean/Odd9.lean).

## 八坏时的九个精确值

恰有八个坏项，允许自适应检测任意非空子集。最少的最坏检测次数在 27 至 29 项时为 24，30 至 32 项时为 25，33 至 35 项时为 26。每组分别验证左端下界和右端上界，中间值由单调性得到。三行都有无附加前提的 [Lean 证明](../../lean/Beyond/Flats.lean)，其中八坏时的统一公式为 $M(n,8)=\min\{n-1,15+\lfloor n/3\rfloor\}$，适用于 $8<n\le35$。在仓库根目录运行 `bash verify.sh odd` 可复核两套程序证书。详见[第一组](first/README.md)和[后两组](second/README.md)。
