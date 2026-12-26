# Two large-test lower bounds on the same input

**pphy96826-coder**

Consider adaptive OR testing with known defective count and pool size
at most four. A large test uses at least three items. On each feasible
path write $P$ and $N$ for the numbers of positive and negative large
tests, respectively.

**Theorem.** Every correct tree of height at most 23 on $(26,8)$, or at
most 25 on $(27,9)$, has a feasible input on which

$$
P\ge 9 \qquad\text{and}\qquad P+N\ge 10.
$$

Both bounds hold on one path. They are sharp together. In
[`combined.tree.gz`](../combined.tree.gz) all paths satisfy $P\le 9$
and $P+N\le 10$. Exactly 1,398 of the 1,562,275 inputs on $(26,8)$ and
2,159 of the 4,686,825 inputs on $(27,9)$ attain both maxima. These
counts describe this witness.

## How to check

From this directory run `sh run.sh`. The lower proof uses two C++17
implementations. The final witness count also uses Python 3 and gzip.
The script writes to a temporary directory and makes no network
requests. This is a finite computer-assisted result outside Lean.

The first program searches for obstructions and prints its selected
test branches. The second verifies all required roots from those hints
and checks coverage of every query orbit. Its terminal recurrence has
no search-effort cutoff. The witness count adds a joint counter to a
temporary copy of the [forward simulator](../independent/forward.cpp).

## Proof

The joint assertion is equivalent to a single inequality

$$
Q=P+\min(1,N)=\min(P+1,P+N)\ge 10.
$$

We therefore rule out trees whose every path has $Q\le 9$. Charge every
positive large test and only the first negative large test. The
remaining state has an integer allowance $b$ and a flag $c\in\{0,1\}$
that starts at one and is cleared on the first negative large test.
The cost of any suffix is $P+c\min(1,N)$ with the counts taken over
that suffix.

| Test | Positive child | Negative child |
| --- | --- | --- |
| One or two items | $(b,c)$ | $(b,c)$ |
| Three or four items | $(b-1,c)$ | $(b-c,0)$ |

At $b=0$ no splitting large test is available. Deleting items of known
status, omitting deterministic queries or dropping redundant columns
can only reduce the two counts on a simulated path. In particular,
skipping the first negative large test might move a charge later, but
the entire remaining sequence can still cost at most one negative
charge. The isolated-pair compression and ordinary first-test
inequality from the [budget guide](../README.md) apply at fixed $b,c$.
For the optimal height $T_{b,c}$ this gives

$$
T_{b,c}(27,9)\ge\min\{26,\ 2+T_{b,c}(26,8)\}.
$$

It suffices to prove $T_{9,1}(26,8)\ge24$.

The preliminary run excludes height $3d-2$ on $(3d,d)$ for
$1\le d\le8$ with unrestricted width and a vacuous budget.
The basic ordinary bounds of the budget guide remain valid because
every positive large test costs one unit for either value of $c$.
For width four, let $L(n,d,b,c)$ be an ordinary lower bound, zero for
trivial or impossible instances. In increasing order of $n$ take the
maximum of the basic lower bound and the minimum over available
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
isolated-pair restriction. For a state with disjoint positive pools,
prepending a large test to bound its positive branch preserves $c$ on
that branch. The negative branch uses only singles and pairs. The
other pinning arguments and orbit reductions are as in the budget
guide. In particular a failed negative branch is used for subsets only
when the transition in the table remains unchanged. The cache and
every printed hint include the flag.

The programs recheck the unrestricted roots first and then the
width-four root $(n,d,h,b,c)=(26,8,23,9,1)$. A hint consists of the
phase, the five state parameters and three length-prefixed lists of
positive pools, failed positive child queries and failed negative
child queries. The verifier rebuilds each referenced family directly
and independently checks the table transitions. This gives the
required obstruction at $(26,8)$ and hence also at $(27,9)$.

For reproducibility, the search stores 69,794 and 375,871 cache entries
in the two phases. The independent replay uses 56,055 and 176,004 rows,
respectively. Its width-four proof evaluates 93,814 terminal
recurrences directly.
