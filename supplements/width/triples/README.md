# Triples suffice from ten defectives onward on the diagonal

**pphy96826-coder**

A noiseless adaptive OR test returns one if its pool contains a defective.
The objective is to identify all $d$ defectives among $n$ items, with no
error and a known value of $d$. The **width** is the maximum pool size.

The least width allowing a worst-case height of at most $3d-2$ on
$(3d,d)$ is **three for every $d\ge10$**. The same least width gives a
height of at most $3d-1$ on $(3d+2,d)$ for every $d\ge9$.
Each witness here has height 26 on $(29,9)$ and lifts to height
28 on $(30,10)$. The [first tree](strategy.tree.gz) allows at most
20 triples per path, at most 16 positive. The [second tree](compact.tree.gz)
reduces these bounds to **14 and 12**. They hold also at $(3d,d)$
for every $d\ge10$, by [the Lean proof](../../../lean/Budget/CompactTriples.lean).
At the two finite instances, [one C++20 lower check](lower) forces a
path with at least eleven triples, and [another](positive) forces a
path with at least ten positive triples. The lower checks do not
require these two paths to coincide.

At the repository root `bash verify.sh triples` checks both witnesses
and their lifts with two implementations. For the finite lower bounds
run `bash verify.sh triple-lower` and `bash verify.sh triple-positive`.
See [the second replay log](independent/compact.txt) for its counts.
To regenerate the smaller Lean certificate after the first one, from
the repository root run

```sh
set -eu
cd lean
out=$(mktemp -d)
python3 -B tools/generate_compact_triples.py ../supplements/width/triples/compact.tree.gz --output "$out"
for f in "$out"/*.lean; do cmp "$f" "Budget/$(basename "$f")"; done
```

The first tree supplies verified continuations at some states.
The heights and the path budgets hold for the resulting Lean strategy
even when these continuations differ from the raw tree.

## Independent replay

The C++17 verifier uses only the decision tree and the OR rule. No search
program, external data or Lean installation is needed. In this directory run

```sh
set -eu
build=$(mktemp -d)
c++ -O3 -std=c++17 audit.cpp -o "$build/audit"
gzip -dc strategy.tree.gz > "$build/strategy.tree"
"$build/audit" "$build/strategy.tree" 20 3 16
```

Expected summaries, omitting the two histograms per instance, are

```text
n=29 d=9 leaves=10015005 height=26 width=3 max_charged=20 max_positive_charged=16
nodes by pool size 1=9338616 2=611547 3=64841
n=30 d=10 leaves=30045015 height=28 width=3 max_charged=20 max_positive_charged=16
nodes by pool size 1=28921603 2=1017925 3=105486
Both trees verified.
```

Here a charged test means a triple. The three optional numerical arguments
specify the expected maximum number of triples, maximum width and maximum
number of positive triples. The raw file has 20,030,009 little-endian
unsigned 32-bit words in preorder, with the negative child first. Zero is
a leaf. Bit $i-1$ in a nonzero word denotes item $i$. The SHA-256 digests are

```text
798c030294f9cf7ae77df8910f191828afa6e879e56ac116c387b5cfac583cbf  strategy.tree
f67238dd6502c9e20b5850e278302dca85d4c83f0113befd80371f5186617d47  strategy.tree.gz
```

The verifier parses the entire stream, enumerates every admissible input,
and partitions the inputs at each test. Each leaf must have exactly one
input. It rejects empty branches in the raw tree and checks the opening,
height and width. The simulation on 30 items also checks every input.

## Construction

Let $Q_i=\{3i+1,3i+2,3i+3\}$ for $0\le i<6$. Ask these triples in
order until a negative answer or six positives. Let $k$ count the leading
positives. The file gives all continuations. This table describes the
first test after the opening and the height of that continuation.

| $k$ | Inputs | Height left | Next pool |
|---:|---:|---:|:---|
| 0 | 3,124,550 | 25 | 12 |
| 1 | 2,307,360 | 24 | 7, 8 |
| 2 | 1,658,130 | 23 | 10, 11 |
| 3 | 1,152,550 | 22 | 13, 14, 15 |
| 4 | 768,312 | 21 | 16, 17, 18 |
| 5 | 485,055 | 20 | 1, 19 |
| 6 | 519,048 | 20 | 1, 19, 20 |

For $k=3,4$, a positive answer to the next test reduces to row $k+1$
by exchanging $Q_k$ and $Q_{k+1}$. A negative leaves 23 live items,
nine defectives and $k$ known positive triples. In row 5, try the pairs
$\{3i+1,19+i\}$ for $i=0,\ldots,4$ until a negative or five positives.
A negative leaves a known positive pair in the corresponding old triple.
Testing an endpoint removes one defective, giving a restriction of a
23-item, eight-defective problem with the earlier positive pools.
Row 6 starts with $\{1,19,20\}$ and on a positive continues with
$\{2,21,22\}$. The remaining decisions were found by recursive search
on families of fixed-size sets meeting the positive pools. All decisions
are supplied explicitly, so replay does not depend on the search heuristics.

For $(30,10)$, test $\{16,30\}$. A negative leaves 28 items, resolvable
in 27 singleton tests. On a positive test item 30 alone. If defective,
apply the supplied tree. Otherwise item 16 is defective. Use the tree
with item 16 treated as good, deleting it from each pool and skipping
forced outcomes. The other 28 items contain exactly nine defectives.
Neither initial test is a triple. The unrestricted copy of the supplied
tree preserves both reported maxima.

## Propagation and minimality

Fix a width limit at least two and optional bounds on the number of
triples and positive triples when the width is three. Write $F(n,d)$
for the resulting minimum worst-case height, zero at $d=0,n$.

**A known positive pair.** For $0<d<n$ a family with just one specified
positive pair has cost $1+F(n-1,d-1)$. To attain it, test one endpoint
and remove a defective endpoint, simulating the other as known good
if necessary. Conversely, compress the pair into one item $v$ and take
one fewer defective. Simulate a height-$h$ tree on this compressed input
until a test touches the pair. Declare a tested endpoint defective and
skip that positive test. Use the other endpoint as $v$ and delete the
declared defective from subsequent uncertainty, skipping any forced tests.
This saves one test and cannot raise either budget.

If no test has touched the pair at depth $h-1$, at most two original
inputs remain. A compressed candidate omitting $v$ has two expansions
and one containing $v$ has one. If two distinct compressed candidates
$X,Y$ both contain $v$, replace $v$ in $X$ by any member of $Y\setminus X$.
All previous tests avoid the pair. Positives remain positive, and $Y$
ensures that the new item occurs in no negative test. This gives a
candidate omitting $v$, impossible alongside either original candidate.
Thus the compressed input is already determined in this case.

**Extension by two items.** Suppose $F(n,d)\le h\le n-2$. Then
$F(n+2,d)\le h+1$. Induct on $d$, starting with $d=0$. To see that
$F(n-1,d-1)\le h-2$, follow negative singleton answers in the original
tree until its first nonsingleton test. Such a test must occur. With
only singletons a nontrivial instance requires $n-1$ tests in the worst
case, and after $r$ distinct negative singletons the residual height is
still at most $n-r-2$. Restrict the positive branch of that nonsingleton
test to any specified positive pair in it. Compression yields
$F(n-r-1,d-1)\le h-r-2$. Restore the $r$ items at cost at most $r$
using the one-item inequality below. By induction
$F(n+1,d-1)\le h-1$. Now test a pair first on $(n+2,d)$.
A negative costs at most $1+h$ in total, and a positive at most
$2+F(n+1,d-1)\le h+1$.

For completeness the one-item inequality $F(m+1,j)\le1+F(m,j)$
for $j<m$ follows by testing the extra item and using monotonicity in
the defective count below the full population. To prove monotonicity
induct on $m$. For $2\le j<m$, testing a singleton on $(m,j-1)$ costs
at most $1+F(m-1,j-1)$ by induction. The same quantity lower-bounds
$F(m,j)$ by restricting to a specified positive pair. The case $j=1$
is immediate.

Hence $F(n,d)\le n-2$ gives $F(n+3,d+1)\le n+1$ by testing a pair.
A negative leaves $n+1$ items for individual testing. A positive costs
at most $2+F(n+2,d)$. Start with $(30,10)$, and add two items to each
diagonal instance for the shifted claim. The supplied $(29,9)$ is the
remaining shifted case.

**Width two cannot suffice.** For $0<d<n$ set
$A(n,d)=\min(n-1,\lfloor(n+3d)/2\rfloor-1)$ and set $A(n,0)=A(n,n)=0$.
At width two the cost is at least $A(n,d)$ by induction on $n$. The
case $n=d+1$ requires $n-1$ singleton tests in the worst case since
every pair is positive. For $n\ge d+2$, a singleton has negative-branch
cost at least $1+A(n-1,d)\ge A(n,d)$. For a pair use its positive
branch if $n\le3d$, giving $2+A(n-1,d-1)\ge A(n,d)$ by compression.
If $n>3d$, use the negative branch and $1+A(n-2,d)\ge A(n,d)$.
On both stated families this lower bound exceeds the target by one.
