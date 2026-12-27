# One four-item test at the first Hu–Hwang–Wang counterexample

**pphy96826-coder**

[Research note (PDF)](width.pdf) · [LaTeX source](width.tex) · [Companion paper](../../paper/main.pdf)

In noiseless adaptive OR testing, exactly $d$ of $n$ items are defective.
Write $M_w(n,d)$ for the minimum worst-case number of tests under a cap
of $w$ items per test. The population size comes first.

| $(n,d)$ | $M_3$ | $M_4$ | Unrestricted $M$ | Four-item nodes in the supplied strategy |
|---|---:|---:|---:|---:|
| $(26,8)$ | 24 | 23 | 23 | 1 |
| $(27,9)$ | 26 | 25 | 25 | 1 |

For each optimum, every strategy needs some test of size at least four.
The witnesses here each have **one four-item node in the entire tree** and
all other tests have size at most three. Exactly 142,155 inputs reach that
node in each tree. The input count describes these witnesses only.

The [Lean witnesses](../../lean/Budget/JointFour.lean) certify the width-four
upper bounds. The [width-three exclusion](../../lean/Budget/WidthThree.lean) also
has a kernel proof. The [combined result](../../lean/Beyond/FullWidth.lean)
gives both minimum widths. The programs here separately check the
exclusion and the exact node counts of the supplied trees.
The programs are self-contained and need no Lean installation.

## Related results

At $n=3d$ with $d\ge10$, a height of $3d-2$ requires and admits width
three. The theorem [least_width_diagonal](../../lean/Budget/TripleRange.lean)
and the [two sets of triple trees](triples) cover these parameters.
For $n\ge3d$ with $n-d$ even, exactly fifteen points have unrestricted
optimum equal to the singleton-and-pair cost. See [the classification](../../lean/Budget/WidthEven.lean)
and [independent checks](even). For the corresponding question with
$n\ge3d+4$ at either parity, see [the six exceptions](../shift).

## Earlier unrestricted results

[Yolanda101](https://github.com/Yolanda101/minimax-group-testing/blob/0529b290dde85ed7385f4d6ac3f02b4bf45c9589/paper/entropy-bound.md)
reported the finite cases through $d=8$ in the conjectured region.
[NickPlaysCrypto](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/933)
posted a 25-test strategy at $(27,9)$.
[C. D. Spergel](https://doi.org/10.5281/zenodo.25612611)
gave another strategy and reported the unrestricted optima at $(26,8)$
and $(27,9)$. The checks below do not assume these numerical results.

## Replay both trees

Run from the repository directory `supplements/width` with a recent GCC
or Clang and gzip. The commands below use a temporary build directory so
that the repository stays clean. Use the same shell for the following steps.

```sh
set -eu
build=$(mktemp -d)
gzip -dc single.tree.gz > "$build/single.tree"
c++ -O3 -std=c++17 replay.cpp -o "$build/replay"
"$build/replay" "$build/single.tree"
```

Expected output

```text
n=26 d=8 leaves=1562275 height=23 tests_by_size=1457228,88594,16451,1 through_four=142155
n=27 d=9 leaves=4686825 height=25 tests_by_size=4511806,149318,25699,1 through_four=142155
Both trees verified.
```

`replay.cpp` checks the opening, tree shape, pool masks, heights, leaf
uniqueness and number of four-item nodes. It enumerates both input families
independently. The 27-item tree is constructed during replay.

- Test items 16 and 27 together. If negative, test the remaining items
  individually until the input is known.
- If positive, test item 27. When it is defective, use the 26-item tree
  unchanged.
- When item 27 is good, item 16 is defective. Delete item 16 from every
  query in the second copy of the tree and skip forced outcomes. The only
  four-item pool contains item 16 and thus shrinks to a triple in this copy.

The raw file contains 3,124,549 little-endian 32-bit unsigned words
(12,498,196 bytes) in preorder. Zero denotes a leaf. Every nonzero word is
a pool mask with bit $i-1$ representing item $i$, followed by the negative
subtree and then the positive subtree. Each leaf identifies the only
remaining input. The SHA-256 digest of the decompressed file is

```text
5617303f819da4c86fe43d58d8d34d23c5ecfd4eb714a92261fc1b64066c99e5
```

## Recompute the upper and lower bounds

These searches use no tree files or saved bounds. All three programs
exit with status zero on successful verification and nonzero on failure
or an inconclusive result.

```sh
c++ -O3 -std=c++20 check_width.cpp -o "$build/check_width"
"$build/check_width"
c++ -O3 -std=c++17 check_boundary.cpp -o "$build/check_boundary"
"$build/check_boundary"
```

[check_width.cpp](check_width.cpp) verifies the seven continuations in
Section 2 of the note, each with a cap of three. It then clears its cache
and rules out **every** height-23 tree for $(26,8)$ with that cap, allowing
any opening. At its local search limit it counts an unresolved branch
against the attempted proof in either mode. Section 3 transfers the lower
bound to $(27,9)$. The pair strategy in Section 4 and individual testing
give the matching upper bounds for cap three.

```text
k=0 candidates=490314 height=22 OK
k=1 candidates=364344 height=21 OK
k=2 candidates=262684 height=20 OK
k=3 candidates=182331 height=19 OK
k=4 candidates=120447 height=18 OK
k=5 candidates=57915 height=17 OK
k=6 candidates=84240 height=17 OK
large=90392 small=69652 cutoff=36217 isolated=224020
large=355822 small=25850 cutoff=2062 isolated=491308
Height 23 on (26,8) with pool size at most four requires and admits one four-item node.
```

[check_boundary.cpp](check_boundary.cpp) independently rules out shorter
trees at ten unrestricted instances. Section 5 explains why these suffice
for optimality and minimality. The word *first* refers to the smallest
population and defective count in the conjectured region.

```text
M(3,1) >= 2
M(6,2) >= 5
M(9,3) >= 8
M(12,4) >= 11
M(15,5) >= 14
M(18,6) >= 17
M(21,7) >= 20
M(24,8) >= 23
M(26,8) >= 23
M(26,9) >= 25
50316 cached states
```

## Rebuild the note

With pdfLaTeX, Latin Modern and the standard TeX Live LaTeX packages installed,
run the following from the same shell. The output is `"$build/width.pdf"`.

```sh
for pass in 1 2 3
do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$build" width.tex
done
```
