# Ten large tests per path at width four

**pphy96826-coder**

A noiseless adaptive OR strategy must find exactly $d$ defective items among
$n$. Call a test of size at least three *large*. Write $T_b(n,d)$ for
the minimum worst-case number of tests when each query has size at most
four and each path contains at most $b$ large tests, counting both
outcomes. Put

$$
 A(n,d)=\min\{n-1,\lfloor(n+3d)/2\rfloor-1\}\qquad (0<d<n).
$$

The finite check in this directory proves $T_9(29,9)\ge27$, using the
previous boundary and width-four checks. For every $0\le b\le9$ they give

$$
 T_b(29,9)=27,\qquad T_b(n,d)=A(n,d)
 \quad\text{whenever } n>d\ge10.
$$

For every $d\ge9$ the **least large-test budget** permitting height
at most $3d-2$ on $(3d,d)$ is ten.
The same budget is necessary and sufficient on $(3d+2,d)$ for height
at most $3d-1$ whenever $d\ge8$. In both families one can additionally
require at most nine large tests with a positive outcome per path.

## Reproduction and dependencies

Use the accompanying `check_budget.cpp` to establish the unrestricted
equalities $M(3j,j)=3j-1$ for $1\le j\le8$ and the width-four lower bound
$T_9(26,8)\ge24$. Then, from this directory, run

```sh
build=$(mktemp -d)
c++ -O3 -std=c++17 check_diagonal.cpp -o "$build/check_diagonal"
"$build/check_diagonal"
```

```text
Height 26 with at most nine tests of size >= 3 and width <= 4 is impossible on (29,9) (556730 cache entries).
```

This C++17 lower-bound calculation takes no input files. The only prior
numerical bounds it uses are those above. The upper bounds use the two
pair-testing steps below and the width-four witness `combined.tree.gz`
checked by the accompanying `audit.cpp`. This is an independent
computer-assisted result.

## From the finite checks to all larger diagonals

Use the positive-pair identity from the budget proof. Compressing an
isolated positive pair into a single item, with one fewer defective,
reduces the required height by one. The simulation only deletes items
from queries or skips forced outcomes. It therefore preserves width and
both budget restrictions. The same holds for the resulting inequalities

$$
 \min\{n-1,2+T_b(n-1,d-1)\}\le T_b(n,d)
 \le\max\{1+T_b(n-2,d),\,2+T_b(n-1,d-1)\},
$$

where the upper inequality assumes $n\ge d+2$. Adding a single item
raises the optimum by at most one. The upper inequality gives
$T_b(n,d)\le A(n,d)$ by induction, with individual testing for $n\le3d$.

First, $T_9(26,8)\ge24$ gives $T_9(27,9)\ge26$ by the lower inequality.
Thus the boundary equalities $T_9(3j,j)=3j-1$ hold through $j=9$.
For $j\le9$ and $b<j$ this implies $T_b(n,j)\ge A(n,j)$ by induction
on $n$. Up to $3j$ use the boundary and the one-item inequality. For
$n>3j$ a singleton or pair has a negative child containing an ordinary
$(n-2,j)$ instance. A large first test requires $b\ge1$ and has a
positive child containing a specified positive pair. Compression gives
a total cost of at least $2+T_{b-1}(n-1,j-1)$. Either bound gives $A(n,j)$.

Now the new check gives $T_9(29,9)\ge27$, hence $T_9(30,10)\ge29$.
The preceding induction applies to $j=10$ for every $b\le9$.
For $j>10$, the previous count gives

$$
 T_9(3j-1,j-1)=A(3j-1,j-1)=3j-3.
$$

The lower inequality gives the next boundary equality at $(3j,j)$,
and induction on $n$ again gives $A(n,j)$ for all $b\le9$.
This proves the necessary budget of ten on both stated families,
including $(26,8)$, $(27,9)$ and $(29,9)$ by their separate checks.

For sufficiency, write $F(n,d)$ for the optimum subject to both
restrictions of ten large tests and nine positive large tests, with
width four. If $F(n,d)\le h\le n-2$, then $F(n+2,d)\le h+1$.
To see this, induct on $d$ from the trivial case $d=0$. The lower
inequality above yields $F(n-1,d-1)\le h-2$, so induction gives
$F(n+1,d-1)\le h-1$. Apply the upper inequality at $(n+2,d)$.
It follows that a height of $n-2$ at $(n,d)$ yields height at most
$n+1$ at $(n+3,d+1)$ by a pair first. A negative leaves $(n+1,d+1)$,
solvable individually in $n$ tests. A positive reduces to $(n+2,d)$
at total overhead two. The verified height-25 witness at $(27,9)$ now
gives every diagonal claim. Adding two items to each such diagonal
gives the shifted instances from $(29,9)$ onward. The height-23 witness
at $(26,8)$ supplies the remaining case.

## Details of the additional finite check

The exhaustive procedure is the width-four phase of `check_budget.cpp`
with a larger population and one additional possible defective. A state
records the population size, defective count, remaining height and
budget, and the positive pools. The initial state has no known positives.
A positive answer adds a pool. A negative answer removes its items
from the population and all known positives. Both outcomes consume a
level, and both consume one unit for a large test. The search rejects
a state only by a lower bound or by ruling out every possible first test.

The bounds for counts through eight are those of the budget proof. At
count eight and $b\le9$, use $T_b(n,8)\ge24$ for $n\ge26$, by restricting
extra items to be good. At count nine and $b\le9$ use the boundary at
27 and the induction above. The auxiliary table includes budget ten
for the positive-pool restriction. It omits the new count-eight and
count-nine bounds at that budget. Its recursion uses the negative child
of a singleton, both children of a pair, and a negative restriction
deleting four items and a positive-pair restriction for a large test.

The verifier uses the same incidence classes, isolated-pair reduction,
fixed-defective restrictions, candidate counts, capacity checks and
subset pruning as the budget proof. The direct bit-column search
`tiny` handles heights at most five, plus height six in the two
preliminary searches. The three pool-count limits are 4, 9 and 19.
A local search limit or a skipped early negative branch is always
inconclusive. In particular a skip cannot be used to prove a lower
bound on the skipped child. Cache status 3 alone certifies rejection.
No opening is prescribed.
