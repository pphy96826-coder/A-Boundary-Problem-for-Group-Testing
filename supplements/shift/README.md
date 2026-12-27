# Disjoint triples and a path

**pphy96826-coder** · [Paper](shift.pdf) · [LaTeX](shift.tex) · [Raw certificate](shift.xz) · [Decoder](verify_shift.cpp) · [Lean](../../lean/Beyond/Tail.lean)

In the adaptive noiseless OR model, let $M(n,d)$ be the minimum worst-case cost with exactly $d$ defective items among $n$. Let $A(n,d)=\min\{n-1,\lfloor(n+3d)/2\rfloor-1\}$ be the optimum when every pool has size one or two.

For $n>d\ge8$,

$$
M(n,d)\le\min\{n-1,\ 2d+\lfloor n/3\rfloor-1\}.
$$

Width five suffices with at most $\lfloor n/3\rfloor+1$ large tests per path, at most $d+1$ of them positive. Width four suffices with one more large test. A large test contains at least three items. At either parity, for **every** $d\ge1,\ n\ge3d+4$,

$$
M(n,d)=A(n,d)\quad\Longleftrightarrow\quad n=3d+5\ \text{and}\ 2\le d\le7.
$$

In all other cases of this latter range one can save a test with width at most four, at most $d+3$ large tests and at most $d+1$ positive large tests. This comparison is with the best strategy using singles and pairs. At $n=3d$ the displayed upper bound itself only gives $n-1$. See [the main paper](../../paper/main.pdf) for the sharper diagonal classification.

A restriction at $3d+5$ items further illustrates the role of the total allowance. For $d\ge2$, if height $3d$ is possible using at most $d$ large tests, then height $3d-2$ is possible at $3d$ items with at most $d-1$ large tests. In particular $M(29,8)=24$, yet eight large tests only allow height 25. See [PlusFiveLower](../../lean/Budget/PlusFiveLower.lean).

## Verification

From the repository root run `bash verify.sh shift`. It checks 53 trees on 6,821,926 conditional inputs. The two full trees on 26 items supply the first five positive continuations. The other 51 trees cover states with positive triples and a path of positive pairs. Bit zero represents the first item. A zero mask is a leaf and other masks encode tests in preorder, negative child first. Words are unsigned 32-bit little-endian integers. The checker must consume the entire stream.

The [finite base](../../lean/Budget/PathTight.lean) and [recursion](../../lean/Budget/WidthShift.lean) are verified in Lean. See `HHW.Budget.PairTail.uniform`, `six_iff` and `four_suffices`. The six matching lower bounds are [separate finite proofs](../../lean/Odd30.lean). Lean reuses earlier proofs where possible. The raw trees and their precise input counts are checked independently of the proof terms.

```sh
set -eu
cd lean
lake build +Beyond.Tail
out=$(mktemp -d)
python3 -B tools/generate_tight.py ../supplements/shift/shift.xz --output "$out"
for f in "$out"/*.lean; do cmp "$f" "Budget/$(basename "$f")"; done
```

## 中文摘要

对任意 $n>d\ge8$，最多 $\min\{n-1,2d+\lfloor n/3\rfloor-1\}$ 次即可识别全部坏项。构造用到互不相交的阳性三元池，以及从其中一个池延伸的阳性二项池路径。若 $n\ge3d+4$ 且 $d\ge1$，仅当 $n=3d+5$ 且 $2\le d\le7$ 时，单项与二项检测的最优方案仍是任意池大小下的最优方案。其余各点每池至多四项便可节省至少一次。这里的结论没有判定一般的 $n<3d$ 问题。
