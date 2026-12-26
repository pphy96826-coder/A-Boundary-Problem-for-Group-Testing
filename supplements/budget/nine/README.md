# How pool width and the number of large tests interact

**pphy96826-coder** · [Paper](../budget.pdf) · [Independent replay](independent/README.md) · [Lean proofs of both upper bounds on total large tests](../../../lean/Budget/NineFour.lean)

Consider noiseless adaptive OR tests on $n$ items with exactly $d$
defectives. A test of three or more items is *charged*. Let $w$ cap
the size of each test, $b$ cap the number of charged tests on each
path, and $p$ cap the number of **positive** charged tests on each
path. We allow any of these caps to be omitted.

The following criterion is exact for both target heights, 23 on
$(26,8)$ and 25 on $(27,9)$. A tree exists exactly when one row
applies and both indicated lower bounds hold.

| Width cap | Minimum $b$ | Minimum $p$ | Witness |
|---|---:|---:|---|
| $w\le3$ | Impossible | Impossible | [Width supplement](../../width/README.md) |
| $w=4$ | 10 | 9 | `combined.tree.gz` |
| $w\ge5$ | 9 | 9 | `strategy.tree.gz` |

The two minima in each feasible row are attained **simultaneously**.
Both witnesses use a common opening of five disjoint triples and
a disjoint quadruple along the all-positive branch.
The program here proves that even with arbitrary widths, allowing only
eight positive charged tests is insufficient. It then rules out width
four with nine charged tests in total. The impossibility for width
three follows separately from the width supplement. The arguments
below transfer each obstruction from 26 to 27 items. For $w\ge2$,
each failed budget condition raises the optimum height by precisely
one, since pair testing gives heights 24 and 26.

These standalone C++ computations require no external data beyond
the two supplied trees for the upper bounds. They use no Lean
installation or network access.

A [single-path strengthening](samepath/README.md) also holds under the four-item cap. Run `bash run.sh` for the two witnesses and primary lower checks. The independent runs are `sh independent/run.sh` and `sh samepath/run.sh`.

## Reproduce the lower bounds

With a recent GCC or Clang and gzip, run in this directory.

```sh
set -eu
build=$(mktemp -d)
c++ -O3 -std=c++17 check_budget.cpp -o "$build/check_budget"
"$build/check_budget"
```

```text
Eight unrestricted boundary checks passed (69794 cache entries).
Height 23 with at most eight positive tests of size >= 3 is impossible on (26,8) (1889588 cache entries).
Height 23 with at most nine tests of size >= 3 and width <= 4 is impossible on (26,8) (314886 cache entries).
```

## Reproduce the upper bounds

In the same shell, pass the expected total, width and positive count
to the auditor. It checks both complete input families directly and
reports histograms as well as the following summary lines.

```sh
c++ -O3 -std=c++17 audit.cpp -o "$build/audit"
gzip -dc strategy.tree.gz > "$build/strategy.tree"
gzip -dc combined.tree.gz > "$build/combined.tree"
"$build/audit" "$build/strategy.tree" 9 5 9
"$build/audit" "$build/combined.tree" 10 4 9
```

```text
n=26 d=8 leaves=1562275 height=23 width=5 max_charged=9 max_positive_charged=9
n=27 d=9 leaves=4686825 height=25 width=5 max_charged=9 max_positive_charged=9
n=26 d=8 leaves=1562275 height=23 width=4 max_charged=10 max_positive_charged=9
n=27 d=9 leaves=4686825 height=25 width=4 max_charged=10 max_positive_charged=9
```

Each decompressed file is a 26-item decision tree containing 3,124,549
little-endian unsigned 32-bit words in preorder. A zero marks a leaf.
Every other word is a pool mask with bit $i-1$ representing item $i$.
The negative subtree comes first. The raw SHA-256 digests are

```text
1de23fcc0db919fea508510cebd4ffa9c7449a11fe85f05ddde952f7353b5d8b  strategy.tree
c243c215cc6285bf65dc16d59c29fc460c71cc36905d6ea5c560e7d103da06be  combined.tree
```

The earlier tree in the width supplement has just one four-item node
in the entire tree. It uses up to 18 charged tests per path on both
instances. Exactly 14 inputs attain 18 on each instance. These counts
can also be checked by passing its decompressed `single.tree` to
`audit` with expected total 18.

For the lift, first test items 16 and 27 together. On a negative,
resolve the remaining 25 items individually. On a positive, test 27
alone. If defective, use the original tree unchanged. If good, item 16
is defective. Remove item 16 from every query in the second copy of
the tree and skip forced outcomes. This simulates a good item at
position 16 and can only decrease either count. The two initial queries
are uncharged. The copy for defective item 27 preserves the original
maxima.

## Reductions

In these arguments $T_b$ denotes either budget convention at a fixed
width cap $w\ge2$, including the case of no width cap. For an ordinary
instance with $d=0$ or $d=n$, the cost is zero.

Write $\mathcal F(n,d,P)$ for the family of $d$-subsets meeting every
known positive pool in $P$. Restricting the input family and deleting
known items never raises the necessary height or charge count.

**Isolated pair.** Suppose a known positive pair is disjoint from every
other positive pool, the family is nonempty and $0<d<n$. Compress the pair
to one new item $v$, reduce $d$ by one and delete its clause. The optimal
height falls by exactly one at the same $b$. For the upper bound, test
one endpoint, delete a defective endpoint and keep the other as $v$.

For the converse take a height-$h$ tree. A compressed input expands by
making both endpoints defective if $v$ is defective, or exactly one
otherwise. There are at least two original possibilities. If both
endpoints are defective, one can move a defective to a good outside item.
Simulate the tree until a test touches the pair. Assign a tested endpoint
as defective, take that positive answer for free and use the other endpoint
as $v$ thereafter. This saves a test without increasing any pool size.
If no test has touched the pair by depth $h-1$, at most two original
inputs remain. Two compressed candidates, one omitting $v$, would give
at least three expansions. If distinct candidates $X,Y$ both contain $v$,
replace $v$ in $X$ by any item of $Y\setminus X$. All previous positives
are preserved, and $Y$ shows that all negatives are preserved too. This
gives a candidate omitting $v$, again impossible.

**Ordinary instances.** Restricting to a positive pair gives
$T_b(n,d)\ge1+T_b(n-1,d-1)$. Induction on $n$ now gives monotonicity in
$d$ for $0\le d<n$. Indeed, for $d\ge2$ a singleton first test on $(n,d-1)$
leaves either cost bounded by $T_b(n-1,d-1)$. Consequently
$T_b(n+1,d)\le1+T_b(n,d)$ for $d<n$. For $1\le d<n$ one has

$$
 T_b(n,d)\ge\min\{n-1,\,2+T_b(n-1,d-1)\}.
$$

Induct at fixed $d$, starting with the one good item case. A nonsingleton
first test has a positive branch containing a specified positive pair,
so the pair identity applies. For a singleton take its negative branch
and use $1+T_b(n-1,d)\ge\min\{n-1,3+T_b(n-2,d-1)\}$ and the preceding
one-item inequality. In particular, $T_b(26,8)\ge24$ implies $T_b(27,9)\ge26$.

Put $A(n,d)=\min\{n-1,\lfloor(n+3d)/2\rfloor-1\}$ for $0<d<n$.
Individual testing for $n\le3d$ and testing a pair first otherwise give
$T_0(n,d)\le A(n,d)$. A negative pair removes two items at cost one.
On a positive answer the isolated-pair strategy reduces to $(n-1,d-1)$
at total cost two. Induction proves the bound, with the positive branch
finishing immediately after the singleton if $d=1$.

## Lower bounds used by the program

The first phase checks $M(3d,d)=3d-1$ for $1\le d\le8$, where $M$ has no
charge restriction. The budget equals the allowed height in this run.
Each path can contain at most that many positive charged tests, so
this budget is vacuous.
The one-item inequality and restriction to a known good item yield
$M(n,d)\ge\min(n-1,3d-1)$ in this range. Also $M(3d+2,d)\ge3d$ for
$d\le7$. Otherwise a pair first on $(3d+3,d+1)$ and individual testing
after a negative answer would contradict the checked equality there.

For $1\le d\le8$ and $b<d$ we have $T_b(n,d)\ge A(n,d)$. The preceding
bound handles $n\le3d$. For $n>3d$ induct on $n$. An uncharged first test
has a negative branch containing an $(n-2,d)$ instance. A charged first
test requires $d\ge2$. Restrict its positive branch to a positive pair,
giving a total cost at least $2+T_{b-1}(n-1,d-1)$. In both cases induction
gives $A(n,d)$. The function `basic` combines these bounds with binary
leaf capacity, returning zero for a trivial instance.

**Width four.** When both outcomes count, `derive` strengthens the
basic bound. If $L(n,d,b)$ denotes the previously computed bounds, take
the maximum of the basic bound and the minimum of

$$
 1+L(n-1,d,b),\qquad
 \max\{1+L(n-2,d,b),2+L(n-1,d-1,b)\},
$$

and, when $b>0$,

$$
 \max\{1+L(n-4,d,b-1),2+L(n-1,d-1,b-1)\}.
$$

These are lower bounds for a singleton, a pair and a charged query.
For a triple, the negative family can be further restricted by deleting
a fourth good item. If too few items remain to hold all defectives, that
term uses zero for the residual bound. A nonsingleton's positive family
contains a specified positive pair. The table includes $b=10$ for use
in the next restriction.

**Further restrictions.** The program sometimes fixes a set $X$ of up
to two items as defective. Suppose the remaining $t$ positive pools are
disjoint, with $|X|+t\le d$. Put $m=n-|X|-t$, $f=d-|X|-t$, and let
$L(m,f,b)$ be `lower`. Restricting each pool to a positive pair shows
that at least $t+L(m,f,b)$ tests are necessary. The function `residual`
may strengthen $L$ by leaving one pool of size $w\ge3$ uncompressed.
Set $u=L(m+1,f+1,b+1)-2$. If the negative branch of that pool is trivial,
impossible or solvable by $A$ in at most $u$ tests, its positive branch
needs at least $u+1$ tests. Otherwise prepending the charged test would
contradict $L(m+1,f+1,b+1)$. Thus $L(m,f,b)$ can be replaced by its
maximum with $u$. This improvement is nondecreasing in $w$.

A query meeting $X$ is positive on this restriction, so its own cost
must be paid before applying the bound. For a charged query meeting one
of the $t$ pools, fix a queried member of that pool as defective and
follow the positive branch. There remain $t-1$ disjoint pools, the same
$m,f$ and budget $b-1$. Their maximum size is at least the original
second-largest size, taken as zero if $t=1$. This explains the two
forbidden masks and the use of the second-largest pool.

In the width-four phase there is another restriction when all candidates
are explicitly listed. For each candidate $D$, call $i\in D$ removable
if $D\setminus\{i\}$ still meets every known positive pool. Fixing those
$d-1$ remaining items as defective leaves an ordinary $(n-d+1,1)$
instance. With two or more removable items, every member of $D$ belongs
to some such fixed set. If $h<L(n-d+1,1,b)$ this restriction rules out
the state. If $h\le L(n-d+1,1,b)$ a test touching the fixed set is
forbidden, since an extra level would be spent on a forced positive.
The analogous comparison with $b-1$ forbids charged tests.

## Exhaustive first-test check

The remaining height is $h$. A negative branch removes every tested item
from the population and all clauses. A positive branch adds the pool to
the clauses. Every outcome decrements $h$. A charged query decrements
$b$ on a positive answer. In the width-four phase it also decrements
$b$ on a negative answer. Once $b=0$, only singletons and pairs can
split the family within the budget. The verifier removes redundant supersets, singleton
positives, isolated pairs and fixed coordinates. It counts candidates
either by direct enumeration or by inclusion–exclusion,

$$
 |\{D\in\mathcal F:D\cap Q=\varnothing\}|=
 \sum_{I\subseteq P}(-1)^{|I|}\binom{n-|Q\cup\bigcup_{E\in I}E|}{d}.
$$

Only splitting queries matter. Each branch must fit $2^{h-1}$ leaves.
Items with the same incidence in positive pools can be permuted, so a
prefix of each class represents each possible number taken. When
$h<n-1$, a larger query can be shrunk to $n-h$ items. Its positive family
only shrinks and a negative answer leaves $h$ items. A failed positive
branch rules out supersets. A failed negative branch rules out subsets
only when the smaller test has the same charge. The cache stores full
relabeled clauses, $n,d,h,b$ and a search status.

For the width-four phase, `tiny` works directly with at most 64
candidate rows when $h\le6$. Column $i$ marks the rows containing item
$i$. OR queries give unions of columns. Empty or duplicate columns and
columns covering more than half the remaining leaf capacity may be
ignored. The procedure enumerates increasing unions using at most four
columns, or two when $b=0$. A column that adds no row can be dropped
without increasing either cost. Four candidates in two levels require
a 2–2 split, equivalent to one column of size two or two distinct
singleton columns.

Only `true` from `reject` or `tiny` certifies impossibility.
Exceeding a pool-count or local search limit returns `false`, which
makes no assertion. In the width-four phase the verifier also returns
`false` on certain negative branches after up to five disjoint positive
triples. This shortcut forces the search to establish impossibility
using another branch. There is no assumed opening in the lower bounds.
Pool-count limits are 8 in the boundary checks, 4/7/14 in the
positive-only phase and 4/9/19 in the width-four phase. Only cache
status 3 records a proved rejection. The three phases use separate
caches.
