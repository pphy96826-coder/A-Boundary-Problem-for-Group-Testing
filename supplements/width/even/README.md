# Width-three strategies at seven small endpoints

**pphy96826-coder**

For each $1\le d\le7$, this directory supplies a decision tree for $n=3d+4$ items, exactly $d$ defective, of height $3d$ and width at most three. These heights are optimal even without a width limit. In fact $M(3d+2,d)=3d$ for these seven counts by the theorem `HHW.Leu.shifted_iff`. Two extra items can be fixed good.

The trees provide finite checks independent of the general construction in the companion paper. Their counts describe these particular trees. Other trees can use fewer triples.

| Items | Defectives | Inputs | Height | Most triples on a path | Most positive triples on a path |
|---:|---:|---:|---:|---:|---:|
| 7 | 1 | 7 | 3 | 1 | 1 |
| 10 | 2 | 45 | 6 | 2 | 2 |
| 13 | 3 | 286 | 9 | 4 | 4 |
| 16 | 4 | 1,820 | 12 | 7 | 5 |
| 19 | 5 | 11,628 | 15 | 8 | 6 |
| 22 | 6 | 74,613 | 18 | 10 | 7 |
| 25 | 7 | 480,700 | 21 | 12 | 8 |

## Replay and format

Run `python3 -B check.py` from this directory with Python 3.10 or later and the standard library. The program reconstructs all 569,099 inputs and splits each family by its actual OR answer. It checks the node masks, depth and width and requires a unique input at every leaf. It also rejects trailing nodes or bytes.

The file `trees.xz` concatenates seven trees, in increasing order of $d$, before compression. Each node is an unsigned little-endian 32-bit integer in preorder. A zero is a leaf. Otherwise bit $i$ of the word selects item $i$ under zero-based indexing. The negative subtree comes first. For a given $d$ the tree has $2\binom{3d+4}d-1$ words. The SHA-256 digest of the compressed file is

```text
0b2abadee95d8e71e43a5b8c8d155e86c2b5b13c56483288f6aa51bd79891100
```

The search used families of defective subsets and selected queries up to permutations preserving the current positive pools. Neither the verifier nor the mathematical lower bound uses any search estimate.

## Lean

In the Lean project run `lake build +Budget.SmallEven`. The statement `HHW.Budget.SmallEven.seed` gives the height and width guarantee for the seven instances. The individual statements `tree1` through `tree7` in the same namespace also bound total triples per path. Lean checks existence of a strategy and can simplify subtrees by using known upper bounds and positive-pair reductions. The positive-triple counts in the table come from the raw replay.

The optional generator uses `tools/gen.py` and `tools/generate_nine.py` from the Lean project. From this directory with the shell variable `lean_dir` set to that project, run

```sh
temporary=$(mktemp -d)
python3 -B generate.py --lean "$lean_dir" --output "$temporary"
for f in "$temporary"/SmallEven*.lean; do
  cmp "$f" "$lean_dir/Budget/$(basename "$f")" || exit 1
done
```

## Even numbers of good items

Put $g=n-d$ and $A(n,d)=\min(n-1,\lfloor(n+3d)/2\rfloor-1)$. At fixed even $g$ with $2\le g\le18$, a width-three strategy beats $A(n,d)$ precisely when $1\le d\le g/2-2$.

For sufficiency take the endpoint $j=g/2-2$ in the table and descend by one item and one defective at a time. The positive-pair reduction saves two tests at each descent while the height is below $n-1$. For necessity at $d=g/2-1$ use the shifted diagonal lower bound at $d\le7$, and the separate width-three exclusion at $(26,8)$ when $d=8$. At $d=g/2$ use the unrestricted diagonal through $d=8$ and the width-three exclusion at $(27,9)$. All higher defective counts at fixed $g$ follow by the same positive-pair lower inequality. For $g=2$ the shifted point has no defectives and requires no check.

本目录给出七棵树的原始数据、逐输入复验程序和可选的 Lean 源码生成器。好项数 $g$ 为不超过 18 的正偶数时，允许每池至多三项能够优于单测和二元测的最优值，当且仅当 $1\le d\le g/2-2$。阈值中的两项排除见 [Lean 证明](../../../lean/Beyond/FullWidth.lean)。
