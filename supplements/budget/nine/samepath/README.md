# Nine positive large tests and one negative on the same path

**pphy96826-coder**

Consider noiseless adaptive OR testing with exactly $d$ defectives
among $n$ items. Each pool has at most four items. A large test contains
three or four items. Let $P$ and $N$ count positive and negative large
tests on one feasible path. Put

$$
A(n,d)=\min\{n-1,\lfloor(n+3d)/2\rfloor-1\}.
$$

**Theorem.** Let $n>d\ge10$, or let $(n,d)$ be one of $(26,8)$,
$(27,9)$ and $(29,9)$. In every correct tree of height strictly less
than $A(n,d)$, **one input** satisfies

$$
P\ge9 \quad\text{and}\quad N\ge1.
$$

If $d\ge10$, $n\ge3d$ and $n-d$ is even, these bounds are sharp in the
following sense. Height $A(n,d)-1$ can be attained with $P\le9$ and
$P+N\le10$ on *every* path. This also holds in the three listed cases.
Thus a path with $P=9$ and $N=1$ is required in any tree meeting these
caps. In particular this covers all diagonals $(3d,d)$ for $d\ge9$.

## A scalar cost

Charge every positive large test and only the first negative large
test on each path. The cost is

$$
Q=P+\min(1,N)=\min(P+1,P+N).
$$

Consequently $Q\ge10$ is equivalent to $P\ge9$ and $P+N\ge10$.
To obtain the stated form, delete tests with forced outcomes. Apply the
cost obstruction to that pruned tree. If a path with $Q\ge10$ has no
negative large test, take the negative child at the tenth positive
large test. That child has a feasible input, and the previous nine
positive large tests are unchanged. Restoring forced queries cannot
reduce either count.

A remaining state has an allowance $b$ and a flag $c\in\{0,1\}$
that starts at one and is cleared on the first negative large test.
Its suffix cost is $P+c\min(1,N)$.

| Test | Positive child | Negative child |
| --- | --- | --- |
| One or two items | $(b,c)$ | $(b,c)$ |
| Three or four items | $(b-1,c)$ | $(b-c,0)$ |

Equivalently the integer cost $R=2P+\min(1,N)$ has allowance
$2b+1-c$. An even allowance $2b$ bounds $Q$ by $b$, and an odd
allowance $2b+1$ bounds only $P$ by $b$. A positive large test
subtracts two. A negative large test subtracts one from an even
allowance and leaves an odd allowance unchanged.

At $b=0$ no splitting large test is available. Deleting items of known
status, omitting deterministic queries and dropping duplicate columns
can only reduce the two counts on a simulated path. Skipping a negative
large test might move a charge later, but at most one such charge can
be incurred. The isolated-pair identity and ordinary first-test
inequalities in the [budget guide](../README.md) apply for each fixed
$b,c$. Write $T_{b,c}$ for the optimum under the suffix constraint.
The lower inequality is

$$
T_{b,c}(n,d)\ge
\min\{n-1,\ 2+T_{b,c}(n-1,d-1)\}.
$$

## Finite obstructions

The first run excludes height $3d-2$ on $(3d,d)$ for $1\le d\le8$
with unrestricted width and a vacuous budget. The subsequent runs
check width four and prove in order

$$
T_{9,1}(26,8)\ge24, \qquad T_{9,1}(29,9)\ge27.
$$

In particular the first check at width four implies
$T_{9,1}(27,9)\ge26$. After that check, the bounds at $(26,8)$ and
$(27,9)$ apply for $b\le8+c$. Indeed, changing $c$ from zero to one
increases the cost of any path by at most one. These bounds are not
used for $d=9$ if $b>8+c$.

For width four, let $L(n,d,b,c)$ be an ordinary lower bound, zero for
trivial or impossible instances. In increasing order of $n$, take the
maximum of the basic lower bounds and the minimum over available
first-test types of

$$
\begin{aligned}
&1+L(n-1,d,b,c),\\
&\max\{1+L(n-2,d,b,c),\ 2+L(n-1,d-1,b,c)\},\\
&\max\{1+L(n-4,d,b-c,0),\ 2+L(n-1,d-1,b-1,c)\}.
\end{aligned}
$$

The last line is available only for $b>0$. A negative answer removes
at most four items. A positive nonsingleton answer contains the
isolated-pair restriction. The basic lower bounds are binary leaf
capacity, the boundary bounds and their consequences under changes of
population, and the $b<d$ induction below. In particular the spare
column $b=10$ for $d=9$ begins only with leaf capacity.

To bound a disjoint marked family, prepending a large test preserves
$c$ on its positive branch. Its negative branch uses only singles
and pairs. The other pinning arguments and orbit reductions follow
the budget guide. A failed negative branch is used for subsets only
when the transition in the table remains unchanged. The proof cache
and every hint include the flag.

## From the checks to all larger defective counts

For every $b\le9$ the finite checks give
$T_{b,1}(3j,j)=3j-1$ up to $j=10$. At $j=9,10$ use the lower
first-test inequality at the two checked instances.

For any $j$ with these boundary equalities through $j$, we claim

$$
T_{b,1}(n,j)=A(n,j)\qquad(n>j,\ b\le9,\ b<j).
$$

The same induction works for either flag whenever the corresponding
boundary equalities hold for the budgets in use. Up to $3j$ use the
boundary and the fact that adding one item costs at most one test.
Above $3j$, induct on the population. A singleton or pair has a
negative branch containing an ordinary $(n-2,j)$ instance. A large
first test requires $b\ge1$ and has a positive branch containing a
specified positive pair. Compression gives a total cost at least
$2+T_{b-1,1}(n-1,j-1)$. The flag stays one on that branch.
Both lower bounds give at least $A(n,j)$. Singleton-and-pair testing
gives the matching upper bound.

This proves the formula for $j=10$ and every $b\le9$. If $j>10$, the
result at $j-1$ gives $T_{9,1}(3j-1,j-1)=3j-3$. The lower first-test
inequality gives the next boundary equality, and the induction
applies again. Hence a strict improvement on $A$ requires $Q\ge10$
on some path, proving the theorem.

## Sharpness

Write $F(n,d)$ for the optimum with both caps $P\le9$ and $P+N\le10$.
The pair identity preserves both caps. For $n\ge d+2$ it gives

$$
F(n,d)\le\max\{1+F(n-2,d),\ 2+F(n-1,d-1)\}.
$$

If $F(n,d)\le h\le n-2$, then $F(n+2,d)\le h+1$. Induct on $d$,
starting with $d=0$. The lower first-test inequality gives
$F(n-1,d-1)\le h-2$, so induction gives $F(n+1,d-1)\le h-1$.
Apply the upper inequality at $(n+2,d)$.

The [combined witness](../combined.tree.gz) attains heights 23 and
25 on $(26,8)$ and $(27,9)$. A height of $n-2$ at $(n,d)$ gives
height at most $n+1$ at $(n+3,d+1)$ by testing a pair. A negative
leaves $n+1$ items for individual testing. A positive reduces to
$(n+2,d)$ at overhead two. Starting at $(27,9)$ proves sharpness
on every subsequent diagonal. Repeatedly adding two items proves
the claimed parity range, including $(29,9)$.

## Reproduction and scope

Run `sh run.sh` here. The two lower-bound programs use C++17. The
final witness count uses Python 3 and gzip. No network is needed.

The search prints a phase, $n,d,h,b,c$ and three length-prefixed lists
giving the positive pools and signed child suggestions. The separate
replay rebuilds the families, verifies every referenced child and
checks coverage of the test orbits in each required record. Its direct
terminal recurrence has no effort limit.

| Phase | Search entries | Verified records | Terminal checks |
| --- | ---: | ---: | ---: |
| Unrestricted roots | 69,794 | 56,055 | 0 |
| Width four at $(26,8)$ | 375,871 | 176,004 | 93,814 |
| Width four at $(29,9)$ | 423,861 | 220,304 | 43,736 |

The script adds a joint counter to a temporary copy of the
[forward simulator](../independent/forward.cpp). Exactly 1,398 of
1,562,275 inputs on $(26,8)$ and 2,159 of 4,686,825 on $(27,9)$
attain both maxima for this particular witness. The finite
obstructions are computer-assisted results outside Lean.
