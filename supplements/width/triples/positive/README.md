# Ten positive triples are necessary on 29 items with nine defectives

**pphy96826-coder**

In zero-error adaptive OR testing, write $F_b(n,d)$ for the minimum
worst-case number of tests when every pool has at most three items and
each path contains at most $b$ positive triples. Negative triples do
not count against this budget. This supplement proves

$$
 F_9(29,9)=27,\qquad F_9(30,10)=29.
$$

Thus attaining height 26 or 28 respectively at width three requires a
path with at least ten positive triples. More generally, for every
$r\ge0$, height at most $26+r$ on $(29+3r,9)$ requires a path with at
least ten positive triples and $10+r$ or more triples in total.

## Replay

The independent C++20 checker takes no inputs and requires no network
access or proof assistant. Use GCC or Clang in this directory.

```sh
set -eu
build=$(mktemp -d)
c++ -std=c++20 -O3 path_lower.cpp -o "$build/path_lower"
"$build/path_lower"
```

A successful run exits with status zero and prints the following lines.

```text
Eight width-three boundary checks passed.
Seven width-three residual checks passed.
Rejected the continuation after 6 disjoint positive triples.
Rejected the continuation after 5 disjoint positive triples.
Rejected the continuation after 4 disjoint positive triples.
Rejected the continuation after 3 disjoint positive triples.
Rejected the continuation after 2 disjoint positive triples.
Rejected the continuation after 1 disjoint positive triple.
Height 26 on (29,9) is impossible with width <= 3 and at most nine positive triples on each path.
```

This is a computer-assisted proof, separate from any Lean verification.
The main calculation visits fewer than 170,000 cached states. Allow
a few minutes for the full replay. Actual requirements depend on the
compiler and standard library.

## Reductions

An instance $(n,d,P)$ consists of all $d$-subsets meeting each known
positive pool in $P$. An ordinary instance has $P=\varnothing$.
Restriction to a subfamily cannot increase cost. Known good items can be
deleted from pools. A test containing a known defective can be skipped.
Trivial ordinary instances with $d=0$ or $d=n$ have cost zero.

**Isolated positive pair.** If a known positive pair is disjoint from
the other pools, replace it by one item $v$, delete its clause and reduce
$d$ by one. For a nonempty family with $0<d<n$ the optimum drops by
exactly one at unchanged budget. For one direction, test one endpoint,
remove a defective endpoint and simulate the compressed problem on the
rest, retaining the other endpoint as $v$, possibly known good.

Conversely, simulate a height-$h$ tree on a compressed input until a
test meets the pair. Declare a tested endpoint defective and skip that
positive test. Thereafter use the other endpoint as $v$. If no test
has met the pair at depth $h-1$, at most two original inputs remain.
A compressed candidate omitting $v$ has two expansions. One containing
$v$ has one. If two distinct compressed candidates $X,Y$ both contain
$v$, replace $v$ in $X$ by any element of $Y\setminus X$. All positives
are preserved and $Y$ shows that no negative contains the new item.
This produces a third compressed candidate omitting $v$, a contradiction.
So the compressed input is already known. The simulation saves a test and
only deletes items or skips queries.

**Ordinary bounds.** For $0<d<n$, put

$$
 A(n,d)=\min\{n-1,\lfloor(n+3d)/2\rfloor-1\}.
$$

Individual testing when $n\le3d$ and a pair first otherwise give
$F_b(n,d)\le A(n,d)$ by induction. A negative pair removes two items
at cost one, and its positive outcome reduces to $(n-1,d-1)$ at total
cost two.

For the converse comparisons, restriction to a positive pair gives
$F_b(n,d)\ge1+F_b(n-1,d-1)$. Monotonicity in $d$ below the full
population follows by induction on $n$. For $2\le d<n$ a singleton
on $(n,d-1)$ costs at most $1+F_b(n-1,d-1)$ by induction. Testing a
new item now gives $F_b(n+1,d)\le1+F_b(n,d)$ for $d<n$.
In particular

$$
 F_b(n,d)\ge\min\{n-1,2+F_b(n-1,d-1)\}.
$$

Induct on $n$ at fixed $d$. With one good item only singletons can
split the family. A nonsingleton first test has a positive child
containing a specified positive pair. For a singleton use the negative
child, the induction hypothesis and the one-item inequality. This
comparison transfers the new lower bound to $(30,10)$.

## Initial bounds checked without a triple budget

The first search rules out height $3j-2$ on $(3j,j)$ for $1\le j\le8$
at width three. It also checks $(26,8)$ with $k$ disjoint known positive
triples at height $23-k$ for $0\le k\le5$. The seventh residual has
five such triples and one further positive triple meeting the first
in one item and containing two fresh items, at height 17.
In particular $F_b(26,8)\ge24$ for every $b$, so $F_b(27,9)\ge26$.
The same residual obstructions also apply when there are at least
18 good items and eight or nine defectives, after restricting extra
items to known goods and, for nine defectives, fixing one defective.
The routine `old_case` tests the surviving positive pools after that
restriction.

For $1\le d\le9$, the one-item inequality and the checked boundaries
give $F_b(n,d)\ge\min(n-1,3d-1)$. For $d\le8$ and $n\ge3d+2$ they also
give $F_b(n,d)\ge3d$, by the displayed comparison at $(3d+3,d+1)$.
When $b<d$ the lower bound is $A(n,d)$. It holds through $3d$ by the
boundary. For larger $n$, the negative branch of a singleton or pair
contains an ordinary $(n-2,d)$ instance. A triple is possible only
when $b\ge1$. Its positive branch contains a specified positive pair
and costs at least $2+F_{b-1}(n-1,d-1)$ in total. Induction proves
the claim.

The function `derive` combines these bounds with binary leaf capacity
and one step of first-test recursion. Writing $L(n,d,b)$ for the
resulting table, the competing lower bounds for a singleton, a pair
and a triple are

$$
 1+L(n-1,d,b),\quad
 \max\{1+L(n-2,d,b),2+L(n-1,d-1,b)\},
$$

$$
 \max\{1+L(n-3,d,b),2+L(n-1,d-1,b-1)\}.
$$

The triple term is omitted at zero budget. An impossible negative
branch uses zero for its residual estimate. The positive-pair
restriction supplies each nonsingleton positive estimate.

## Extra restrictions in the budgeted search

Fix a set $X$ of at most three items as defective. If the remaining
$t$ positive pools are disjoint and $|X|+t\le d$, let
$m=n-|X|-t$ and $f=d-|X|-t$. Restrict each pool to a positive pair
and compress to obtain a lower bound of $t+L(m,f,b)$.

To strengthen this bound one may leave a triple uncompressed. Set
$u=L(m+1,f+1,b+1)-2$. If the triple's negative branch is trivial,
impossible or solvable by $A$ in at most $u$ tests, its positive branch
requires at least $u+1$ tests. Otherwise asking that triple first would
contradict $L(m+1,f+1,b+1)$. Thus with a triple present the residual
estimate $L(m,f,b)$ may be raised to $u$ if larger.

A test touching $X$ is forced positive on this restricted family and
spends one level first. A triple meeting one of the $t$ pools can also
be forced positive by fixing a queried member of that pool as defective.
The $t-1$ other pools have the same $m,f$ and budget $b-1$. Their
largest size is at least the previous second-largest size. This explains
the forbidden masks and the two largest sizes in `restrictions`.

For an explicitly listed candidate $D$, any $i\in D$ such that
$D\setminus\{i\}$ meets all pools lets us fix $d-1$ defectives.
The remaining instance is ordinary with $n-d+1$ items and one defective.
If two or more choices of $i$ work, each member of $D$ belongs to at
least one resulting fixed set. Comparing the available height with
$L(n-d+1,1,b)$ can reject the family or forbid a first query meeting
those fixed items. A triple uses budget $b-1$ after its forced answer.

## Exhaustive search and safeguards

The first search enumerates candidate sets directly. The second stores
$n,d,P$, remaining height $h$ and remaining budget $b$. Both remove
redundant clauses, fixed items and isolated pairs. A negative test
removes its items from the population and positive pools. A positive
test adds a clause. Every test spends a level. A positive triple in the
second search spends one budget unit as well. With $b=0$ no informative triple
is allowed. Counts use direct enumeration or inclusion–exclusion over
the positive pools.

Each branch must fit $2^{h-1}$ leaves. Within a class of items of
identical incidence, one prefix represents every subset of that length.
Tests larger than $n-h$ can be shrunk to $n-h$ when $h<n-1$. The
positive family only shrinks and a negative answer leaves $h$ items
for individual testing. A failed positive branch excludes supersets.
A failed negative branch excludes subsets, since all negative
outcomes have the same zero charge.

With at most 64 rows the searches may work with bit columns. A test
is a union of columns. Duplicates and columns adding no rows can be
omitted. Four candidates in two levels require a 2–2 split, obtainable
exactly from a column of size two or two different singleton columns.
An exhausted search allowance is inconclusive. At height six the second
search can revisit a preliminary bit-column check by ordinary branching.

Reordering positive pools merely improves cache reuse. The cache
stores full incidence data or full relabeled pools. Hash collisions do
not identify unequal keys. The small bit-column caches compare complete
masks before reuse.
In the first search only false proves rejection. In the second search
only true, cached as status 3, proves rejection. Preliminary limits on
the number of pools, skipped subfamilies and local effort cutoffs
cannot certify rejection.

The main search starts at the full $(29,9)$ instance without a
prescribed opening. A common branch in the search consists of six
disjoint positive triples. The progress messages report rejected states
on that branch. The root still requires a rejection for every possible
first pool, and the same condition holds at every unresolved child.

## Extension with nine defectives

At width three a height-26 tree on $(30,9)$ would leave at least
27 items on the negative branch of its first test, with only 25 tests
left. Restricting to 27 items contradicts the verified lower bound at
$(27,9)$. Thus height 26 is impossible on 30 or more items with nine
defectives even with no triple budget.

Now follow $r$ successive negative answers on $(29+3r,9)$. This path
exists since at least 29 items remain available throughout. At height
at most $26+r$, the resulting instance has height at most 26. Exactly
29 items must remain by the preceding observation. All $r$ tests
therefore had size three and used disjoint items. The remaining
$(29,9)$ tree requires at least ten positive triples on some path.

## Positive allowance for every count beyond nine

Let $G_b$ denote the height with only the restriction $p\le b$ at
width three. The calculation gives $G_9(29,9)=27$. For every $n>d\ge10$ one has
$G_9(n,d)=A(n,d)$. In particular, any saving over $A$ in this range
requires a path with at least ten positive triples.

Induct on $d$. For $d=10$ the comparison at $(30,10)$ gives the
ordinary height $3d-1$ at $n=3d$. For $d>10$, use the induction
hypothesis at $(3d-1,d-1)$, where $A=3d-3$, and the same comparison.
The one-item inequality covers smaller populations. Increase $n$
above $3d$ one at a time. A singleton or pair has a negative branch
containing $(n-2,d)$, so its total cost is at least
$1+A(n-2,d)=A(n,d)$. A triple has a positive branch containing a
specified positive pair, for a total cost of at least
$2+G_8(n-1,d-1)$. If $d=10$ the earlier $b<d$ result at nine
defectives supplies $G_8(n-1,9)=A(n-1,9)$. For larger $d$ the same
equality with $d-1$ defectives follows from the induction hypothesis
and monotonicity in the allowance. Thus a triple also costs at least
$2+A(n-1,d-1)=A(n,d)$. Pair testing gives equality.
