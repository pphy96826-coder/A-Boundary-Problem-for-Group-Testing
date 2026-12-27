# Finite lower bounds for adaptive OR group testing

**pphy96826-coder** · [Main paper](../../paper/main.pdf) · [中文证明](README.zh-CN.md)

An adaptive test asks whether a chosen nonempty subset contains a defective item. The next test can depend on prior answers. Write $M(n,d)$ for the minimum worst-case number of tests required to identify exactly $d$ defectives among $n$ items with zero error.

Each row below proves a strict lower bound $M(n,d)>t$ by a C++ and Python computation. The pair strategy in Section 1 supplies the matching upper bound $t+1$. The rows are independent proofs. Separate Lean proofs cover [37 items](../../lean/Scale37.lean), [40 items](../../lean/Scale40.lean) and [43 items](../../lean/Scale43.lean). They do not depend on the two-stage computation below. Section 6 uses the 43-item case and general theorems from the main paper to deduce the threshold for individual testing through 46 items.

## Reproduction

Use Bash, Python 3.10 or later and a C++17 compiler with signed 128-bit integers and GCC-compatible bit operations, such as GCC or Clang. The Python code uses only the standard library. From this directory run

```bash
bash run.sh
```

This builds a temporary executable, runs the regression tests and verifies every listed root. A nonzero exit code means that verification failed. Leave assertions enabled. Set `CXX` or `PYTHON` to choose the compiler or interpreter. On macOS, `SDKROOT` can select an installed SDK. The computation uses only files in this directory.

| $n$ | $d$ | Excluded height $t$ | $M(n,d)$ | First-stage checks | Early hints | Emitted | Distinct | Expanded |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 37 | 12 | 34 | 35 | 102,953 | 0 | 682 | 677 | 1,376 |
| 40 | 13 | 37 | 38 | 139,711 | 8 | 775 | 764 | 5,291 |
| 43 | 14 | 40 | 41 | 390,640 | 18 | 2,473 | 2,441 | 20,787 |

A first-stage state revisited at a larger budget counts as another check. The second stage merges equivalent emitted states and checks all possible first queries at each expanded node. Each line of `proofN.cert` gives a tuple `(n, d, k, E, t)` as defined in Section 4. It only suggests which states to expand. Every expansion is proved. Missing, repeated or unused expansion hints cause an error.

Here `N` stands for the number of items at the root. The 37-item proof uses only `proof37.cert`. The larger cases also use `earlyN.cert` to designate extra states for the second stage. Each line lists `n d t` followed by positive pool masks in decimal notation. Matching requires equality of the parameters and every mask. The second stage must prove each of the designated states.

For a subset of the rows, run `bash run.sh 37` or `bash run.sh 37 40`. Further cases within the same rules can be added to `ROOTS` in `verify.py` with their own `proofN.cert`, `earlyN.cert` and expected counts. The first stage checks size limits and stops on exceeding its search budget. A stopped computation proves nothing.

## Correction to an earlier draft

An earlier checker deleted the positive pools containing an item fixed as defective but left both the item count and defect count unchanged. That could exclude a feasible tree. For example, on four items with one defective and one known positive pool containing all four items, the tests with masks 3 and 5 distinguish the candidates by answer pairs 11, 10, 01 and 00. The earlier rule could accept a false claim that two tests were insufficient.

The current `pin_child` accounts for the fixed defective and then for any forced singletons and isolated pairs. With $s$ additional forced singletons and $p$ isolated pairs, the child has parameters $(n-1-s-p,d-1-s-p,t-1-p)$. The file `test.py` checks the four-item counterexample, the child parameters, parity sums and small instances solved directly by enumerating all OR queries. Only the corrected computation reported in the table is used here. The earlier draft's other numerical claims are excluded.

Sections 1–4 describe the single-layer reductions and the enumeration of tests. Section 5 proves the stronger count across layers of the same parity used by both stages.

## 1. Reductions and general bounds

A state consists of $n$ unresolved items, $d$ defectives, a budget $t$, and a family $F$ of known positive pools. The candidates are exactly the $d$-sets meeting every pool. Write $C_j$ for the corresponding count at size $j$. A height-$t$ tree has at most $2^t$ leaves, so $C_d>2^t$ rules it out. It suffices to consider informative first tests, those with two nonempty branches. A restriction of either branch that cannot be solved in $t-1$ tests rules out the test.

Delete items proved good. Fix any known positive singleton as defective, and discard all pools that contain it. A pool containing another positive pool is redundant. In a restriction that fixes items, any later query touching a fixed defective has a known answer, and fixed good items can be omitted.

### Isolated positive pair

Suppose $n>d$ and a known positive pair $x,y$ meets no other pool. Fix $x$ as defective, delete it and the pair, and leave $y$ unconstrained. If the original nonempty problem can be solved in $t$ tests, the smaller one can be solved in $t-1$ tests.

To see this, every smaller candidate extends by adding $x$. There is a smaller candidate with $y$ good. Indeed, if $y$ is defective, move that defect to an outside good item, preserving all positive constraints. A candidate with $y$ good has a second extension obtained by interchanging $x,y$. Thus the original problem has at least two candidates, or at least three if the smaller problem has at least two.

Induct on the height of the original tree. A singleton smaller problem requires no test. Otherwise $t\ge2$. If the first test touches the pair, fix a tested endpoint as defective and use the positive branch. The two endpoints are interchangeable. If it misses the pair, repeat the test on the smaller problem and apply induction in each nonempty branch. If a branch has no good item left, the smaller problem in that branch is already determined, and $t-2\ge0$.

### Lifting bound

For $1\le d<n$ one has

$$
M(n,d)\ge\min\{n-1,\,2+M(n-1,d-1)\}.
$$

First prove $M(n,d-1)\le M(n,d)$ by induction on $n$. For $d=1$ the claim is immediate. In the smaller-defect problem test one item $x$ of the original first pool. If it is good, simulate the original positive branch with $x$ temporarily made defective, then restore it. If it is defective, the original positive branch with $x$ fixed solves the remaining $n-1$ items at defect count $d-1$. Induction lets the same budget handle $d-2$. Consequently, for $1\le d<n$ a singleton test gives the upper inequality in

$$
M(n,d)\le M(n+1,d)\le1+M(n,d).
$$

The left inequality follows by adding a known good item. Both inequalities also hold trivially for $d=0$.

Now induct on $n$ for the lifting bound. With one good item only singleton tests are informative, requiring $n-1$ tests. Otherwise consider a tree of height $t<n-1$. If its first pool has at least two items, require a tested pair to be positive and compress it. This leaves the unrestricted problem at $(n-1,d-1)$ with budget $t-2$. For a singleton first test the negative branch gives $M(n-1,d)\le t-1<n-2$. By induction $M(n-2,d-1)\le t-3$, so $M(n-1,d-1)\le t-2$.

In particular, for $F=\varnothing$ and $t<n-1$, a tree is impossible whenever some $0\le j<d$ satisfies $2j\le t$ and $\binom{n-j}{d-j}>2^{t-2j}$. This follows by iterating the lifting bound and applying the leaf count.

### Pair upper bound

For $1\le d<n$,

$$
M(n,d)\le\left\lfloor\frac{n+3d}{2}\right\rfloor-1.
$$

When $n=d+1$ test individually. Otherwise test a pair. A negative result leaves $(n-2,d)$. On a positive answer, test one endpoint. A defective endpoint leaves $(n-1,d-1)$. A good endpoint certifies the other as defective, leaving $(n-2,d-1)$, which can be padded by a known good item. Thus

$$
M(n,d)\le\max\{1+M(n-2,d),\,2+M(n-1,d-1)\}.
$$

Induct on $n$, using zero tests in a subproblem with all or no items defective.

## 2. First stage

`reach.cpp` maintains pools of size two or three, with no isolated pair. Two pools have at most one item in common, and an item belongs to at most two pools. Call items in zero, one or two pools **free**, **private** or **shared**, respectively. In each connected component the code stores all pool masks after relabelling. The relabelling retains each intersection and the number of private items in each pool. A hash hit requires equality of the full integer vectors.

The same $(n,d,F)$ needs only the largest budget encountered. This reuse is acyclic. Every step reduces the budget, and a step preserving both $n,d$ adds a new nonredundant pool. Such a step cannot remove an old pool. A key cannot recur among its own descendants.

With one good item the lower bound is $n-1$, since the known pools are automatically positive. With two good items and $n\ge5$ the lower bound is $n-2$. Fix a tested item as defective at each step until five items remain. At that point the two good items can occupy any pair except for at most five positive pairs, by the degree bound. At least five candidates remain, requiring three tests.

For a component with $u$ items and pool family $R$, inclusion-exclusion gives the ordinary counting polynomial

$$
P_R(x)=\sum_{B\subseteq R}(-1)^{|B|}(1+x)^{u-|\bigcup B|}.
$$

Multiply the component factors and $1+x$ per free item to obtain $C_j$ as the coefficient of $x^j$. The C++ bounds are $n\le49$, $d\le16$ and at most 26 pools in a component. Coefficients of disjoint products are bounded by $\binom{49}{j}$ and fit signed 64-bit integers. The signed inclusion-exclusion sum before cancellation has magnitude at most $2^{26}2^{49}$ and uses signed 128-bit integers.

After the direct bounds, states with $399C_{d-1}\le101C_d$ go to the second stage for proof. So do exact matches in `earlyN.cert`. All others use the following branch choices. Let $m$ count pools, $c$ count pairs with one private item, and $j$ count triangle components consisting of three pairs. Take $r=53$ for the 37-item root and $r=50$ for the larger roots. Use region A when $25(n-m-t)+14c+25j\le r$ and region B otherwise. Both numerical cutoffs only select how to prove a state.

Charge one test and use the first applicable rule for every informative query.

1. If the query contains a shared item, fix it as defective. If it contains two private items of the same triple, require this pair positive, remove the redundant triple and compress the pair.
2. In region A, fix any tested private endpoint of a pair as defective.
3. If two private items remain available, require a tested pair from different pools to be positive.
4. For a singleton give a negative answer.
5. Suppose the query contains at least three items and at most one private item. For the 37-item root use a positive triple consisting of three free items or one private item and two free items. For the larger roots in A, use two tested free items as a positive pair and compress the pair. In B, if there is a private endpoint of a pair, use that endpoint and one free item as a positive pair. Otherwise require a positive triple consisting of three free items or a private item of a triple and two free items.
6. For two free items use a positive pair and compress it in A, or answer negative in B. For one private item of a triple and a free item answer positive in A and negative in B. For one private endpoint of a pair and a free item the remaining case is B, where the answer is positive.

With only two good items, a test of three or more items is uninformative. Adding a pool after the preceding rules touches at most one private item of each old pool, preserving the degree and intersection bounds. After a negative answer shorten the affected pools and apply the reductions of Section 1. Pair compression always requires a remaining good item.

The functions `hard`, `local` and `mixed` cover choices involving only free items, a single old component, or two different old components. Private items of the same pool are interchangeable. An informative query of any size is covered because the selected restriction of a positive branch can ignore its other tested items. Negative answers are used only for the full query.

## 3. Weighted leaf bounds

For a height-$t$ tree, the coefficient of $x^d$ in the product of ordinary counting factors is at most $2^t$. The same inequality holds with the following replacements on disjoint components. All remaining items and constraints form the ordinary external factor. Write $\wedge$ for coefficientwise minimum.

* An isolated positive triple $K$ has factor $A=3x+3x^2+x^3$. Choose one $e\in\{54,75,95\}/1000$ for the group, put $\mu=1+e$ and $B=x(3-e+4x+\mu x^2)$. For $k$ triples use $W_0=1$ and $W_k=(\mu A W_{k-1})\wedge(BW_{k-1})$, resetting the leading coefficient to one at each step.
* The component $S$ has pools $abc,ad,be,cf$. Call $a,b,c$ inner and $d,e,f$ outer items. Its ordinary factor is $R=x^3(7+12x+6x^2+x^3)$. Put $\nu=1333/1000$, $U=x^3(8+16x+8x^2+\nu x^3)$ and $V=x^3(8-\nu+16x+(8+\nu)x^2+\nu x^3)$. For $s$ copies set $L_0=1$ and $L_s=(\nu R L_{s-1})\wedge(VL_{s-1})\wedge(UL_{s-1})$, again resetting the leading coefficient to one at each step.
* The component $O$ has pools $abc,bh,ch$. Replace $P=x^2(4+4x+x^2)$ by $Z=x^2(4+4666x/1000+x^2)$.
* An odd cycle of $\ell$ pairs has ordinary factor $D$. Replace $D_r=[x^r]D$ by $\lfloor 2rD_r/\ell\rfloor$ for $r<\ell$, keeping the leading coefficient one.

### Proof of the simultaneous bound

Induct on tree height. All factors have the same support as their ordinary versions and leading coefficient one. In a nonempty layer with at least one good item, a weighted component gives at least two candidates. If it is mixed, count the assignments at its given defect count. If all its items are defective, exchange one with an outside good item. In particular the presence of $K,S,O$ gives at least three, six, four candidates respectively. Thus at a leaf the weighted inequality holds. If the first test misses every weighted component, sum the ordinary external factors of the two branches and apply induction.

When a test meets a weighted cycle, fix one tested item as defective in the positive branch and treat that cycle as ordinary. By rotation this keeps $rD_r/\ell$ assignments at size $r$, enough after doubling for the test. The code checks this bound for every possible tested position.

For the remaining cases define $H=x(2+x)$, $G=x^3(4+4x+x^2)$ and $J=x^2(3+x)$. These count assignments when a specified item in $K$, an outer item in $S$, or item $a$ in $O$ is good, respectively. The following comparisons are coefficientwise. In each case take a restriction of the positive branch, treat the affected components as ordinary, and keep the other weights. A factor of two pays for the first test, and each additional factor of two comes from compressing an isolated positive pair.

* For two items of one $K$, require their pair positive and use $2(A-x)\ge B$.
* For an inner item of $S$, fix it as defective and compress the two remaining pairs, giving $8x^3(1+x)^3\ge U$. For two outer items of the same $S$, use $2(R-x^3(2+x))\ge U$.
* For two different $K$ components, outer items in two different $S$ components, or a $K$ and an outer item in $S$, use $2(A^2-H^2)\ge B^2$, $2(R^2-G^2)\ge U^2$, or $2(AR-HG)\ge BU$.
* For item $h$ in $O$ fix it as defective, giving $2x^2(3+3x+x^2)\ge Z$. For $b$ or $c$ fix it as defective and compress one pair, giving $4x^2(1+x)^2\ge Z$.
* For item $a$ in $O$ together with a $K$ or an outer item in $S$, use $2(AP-HJ)\ge BZ$ or $2(RP-GJ)\ge VZ$. For item $a$ in each of three different $O$ components, use $2(P^3-J^3)\ge Z^3$.

The recurrence for $W$ or $L$ allows successive factors $B$, $U$ or $V$ to be used as upper bounds on the corresponding weights. The remaining queries require combining the two branches. Multiply the inductive inequalities for the positive and negative branches by nonnegative factors summing to two. Their combined upper bound is $2^t$. In the ordinary external factor, group assignments by whether the external part of the query already contains a defective. This grouping is only for calculating coefficients.

* For a single tested position of one $K$ and any ordinary external items, use factors $\mu,2-\mu$. With an external hit the contribution is $\mu A$. Otherwise the positive branch fixes the position defective, while the negative branch leaves an isolated pair. The combined contribution is $\mu x(1+x)^2+(2-\mu)2x(1+x)=B$.
* For a single outer position of one $S$, use $\nu,2-\nu$. With an external hit the contribution is $\nu R$. Otherwise the negative branch fixes the corresponding inner item as defective and leaves two isolated pairs. One gets $\nu(R-G)+(2-\nu)4x^3(1+x)^2=V$.
* In either preceding case, if the negative branch has no good item left, its unique candidate still permits the required factor two or four. The parent state has at least three or six candidates, respectively, so $2^{t-1}$ is at least two or four.
* For item $a$ in each of $u=1,2$ copies of $O$, the negative branch leaves a triangle in each copy. Use the cycle weight $Y=x^2(4+x)$ and branch factors $4/3,2/3$. The comparisons are $(4/3)P^u\ge Z^u$ and $(4/3)(P^u-J^u)+(2/3)Y^u\ge Z^u$.

These cases exhaust the informative first tests. The function `checkfirst` uses integer comparisons after removing the initial powers of $x$ and clearing denominators.

## 4. Checking all first tests in the second stage

A state in `verify.py` records $(n,d,k,E,t)$. The number of isolated triples is $k$. The tuple $E$ lists the remaining connected components, each as a tuple of integer masks on local item labels. All other items are free. The function `normalize` removes redundant pools, separates forced singletons, isolated pairs and isolated triples, and relabels each remaining component with its full incidence data.

At entry, `d_alias` also merges instances of one explicit isomorphism class. On ten items there are five disjoint pairs and two disjoint triples. Each pair meets each triple in at most one item, and each pair meets at least one triple. The six triple positions force one pair to join the two triples and two other pairs to meet each triple separately. This determines the component up to permutation.

If a direct or weighted leaf bound fails to exclude a tree, `ways` checks every informative first test up to symmetry. An isolated triple can contribute zero, one or two items. Taking all three would force a positive result. Write $a,b$ for how many triples contribute one and two items, respectively, and $y$ for the number of tested free items. Within every other component group items with identical pool memberships. A permutation within a group preserves the state, so `qparts` only needs a prefix of each group. Choices giving the same negative local state can be grouped, but all representatives are retained for checking the positive branch.

For the single-layer version write $C=C_d$ and $h=2^{t-1}$. Section 5 replaces $C$ and the branch counts by sums over degrees of the same parity. If the negative count for a partial query is below $C-h$, its positive count already exceeds $h$. Extending the query can only increase that positive count. A partial query that forces a positive answer has no informative extension. These facts justify pruning during enumeration. The same restriction argument allows a weighted positive lower bound for just two positions of a triple, or just one position in each of several triples.

For each remaining full query the program computes the exact negative count and subtracts it from $C$ for the positive count. If either exceeds $h$ the query is excluded. The weighted test on the positive branch uses the ordinary positive counting factor on the touched components and the free items, retaining all applicable weights on the untouched components.

Other ways to exclude the query use one of the following restrictions.

* On the negative branch delete the tested items, fix all forced singletons and compress isolated pairs while a good item remains.
* On the positive branch fix a tested item as defective or add the entire query as a positive pool. Fixing an item subtracts one from each of $n,d$, in addition to the reductions for any residual forced singletons and isolated pairs. For a grouped query, these arguments must work for every relevant representative.
* Require a subset of the query to be positive. The program tries free subsets of sizes three, four or five, a pair of items from one isolated triple, one tested item apiece from two isolated triples, or one tested item of an isolated triple with one or two free items. A positive pair inside one isolated triple can be compressed after discarding the triple.

Every recursive call must use a strictly smaller budget. The optional size limits only skip an attempted proof route. A node is accepted only after every informative first test has been excluded. The checker also requires that the set of expanded nodes coincide with the set in the supplied certificate.

## 5. Weighted leaf bounds across layers of the same parity

Let $0\le d<n$ and suppose the positive constraints admit at least one $d$-set. Let $Q(x)$ be a product of the counting factors of Section 3, with any of the permitted weights. If a height-$t$ OR decision tree identifies all feasible $d$-sets, then

$$
2^t\ge\sum_{j=0}^{\lfloor d/2\rfloor}[x^{d-2j}]Q(x).
$$

### Synchronization

Prune any test whose answer is determined on the exact layer. The resulting full binary tree has at least one feasible $d$-set at each node. Feed it any feasible smaller set with the prescribed parity. At each node let $U$ be the items still possible after removing the union of all negative tests on the path. We have $|U|\ge d$. If a smaller set reaches a leaf, then $|U|=d$. Otherwise there would be at least two ways to enlarge the smaller set to a $d$-set in $U$, both obeying every positive constraint by upward closure.

The leaf cannot be the root because $d<n$. Its last answer must be negative. Indeed, a positive answer would leave $U$ unchanged, so the parent already had at most one feasible $d$-set. Let $a$ be the depth of the leaf and let $y$ be an item newly excluded by the last answer. Define

$$
X=\{x\in U: U\setminus\{x\}\text{ meets all positive constraints on the path}\}.
$$

Every feasible input reaching this leaf contains $U\setminus X$. The positive sibling contains each $(U\setminus\{x\})\cup\{y\}$ for $x\in X$. Within this family the only unknown is which item of $X$ is good. An informative test can separate at most one possibility, since testing two or more members of $X$ always gives a positive result. The sibling therefore needs at least $|X|-1$ tests. Both children are at depth $a$, so $t-a\ge |X|-1$.

At the original leaf we can now test all but one item of $X$ individually. The parity of the total number of defectives determines the last item. If there is no smaller input at the leaf, no extension is needed. The resulting tree distinguishes all allowed layers at once without increasing the worst-case height. In particular it preserves any first test informative on the exact layer. The condition $d<n$ is essential here. For $d=n$ the unrestricted exact layer has one input and a tree can have height zero even when smaller layers are nonempty.

### Extending the weighted argument

For the induction, allow an arbitrary upper limit and a fixed parity on the number of defectives. The upper limit may exceed the number of remaining items. Fixing defective items decreases the limit by their count, with a corresponding parity shift. Removing known good items preserves both.

For any such family containing at least one input with a good item, isolated-pair compression still saves one test. Fixing an endpoint defective leaves a smaller input with a good item, interchanging the two endpoints first if necessary. If the free endpoint is defective, exchange it with an outside good item to obtain a smaller input with that endpoint good. Both extensions inside the pair are possible. Thus a nonempty smaller family gives at least two original inputs, and two or more smaller inputs give at least three original inputs. Induction on height now works as in Section 1. When the first query misses the pair, a child containing only the all-defective input already determines the compressed input. The inequality $t\ge2$ in the nontrivial parent leaves enough budget in this case.

Every comparison in Section 3 holds coefficientwise. The positive and negative restrictions, the shifts for fixed defects, and the grouping by the ordinary external assignment preserve the specified parity. Summing over the allowed degrees therefore preserves each comparison. A family containing only the all-defective input has weight one because the leading coefficients are one. For a family with a good item in some input, the presence of a weighted $K,S,O$ gives at least three, six, four inputs respectively, as is seen in that one layer alone. Thus a branch containing only the all-defective input still has the budget for the factor two or four used when the usual pair compression cannot be made. This proves the weighted bound on the synchronized tree.

### Implementation

The first stage of the 37-item proof uses only the exact layer. The larger roots use $C_d+C_{d-2}+\cdots$ for the leaf bound, including after iterating the lifting inequality. The ratio test for sending states to the second stage still uses $C_d$ and $C_{d-1}$ separately. An additional lower bound uses the weights $W_k$ of Section 3 for the $k$ isolated triples, with $e=75/1000$. The implementation rounds each coefficient down to a multiple of $2^{-18}$ after each step. All operations are monotone in the coefficients, so this gives a valid lower bound. The leading coefficient remains one.

In `reach.cpp` the array `parity[f][j]` stores $\binom f j+\binom f{j-2}+\cdots$. Ordinary counts sum to at most $2^{49}$. The scaled weighted sum is bounded by $2^{18}2^{49}(1.075)^{16}<2^{69}$ because $W_k\le(1.075 A)^k$ coefficientwise. The recurrence before division by 1,000 also fits signed 128-bit integers.

The second stage, `verify.py`, uses the same polynomials but changes coefficient extraction. For polynomials $A,B$ it returns

$$
\sum_i A_i\bigl(B_{r-i}+B_{r-i-2}+\cdots\bigr)
$$

at index $r$, with out-of-range entries zero. Fixed defects decrease $r$, which also shifts the parity correctly. The verifier requires $n>d$ at every recursive state. If any smaller input is feasible, upward closure extends it to the exact layer. An empty family cannot rule out a tree.

An informative first test on the exact layer is still informative on the union of layers. Synchronization preserves this test, so the combined leaf bounds apply in its branches. If the verifier instead uses a recursive restriction, it suffices to take that restriction of the original branch on the exact layer. This permits both arguments within the same enumeration.

## 6. From the 43-item bound to the threshold

The pair upper bound and the checked strict lower bound give $M(43,14)=41$. The lifting inequality then yields $M(44,15)\ge\min\{43,2+41\}=43$, with equality by individual testing.

For this final deduction we use the [main paper](../../paper/main.pdf). Define $B(d)$ as the last $n>d$ with $M(n,d)=n-1$. The one-item inequalities in Section 1 make this an initial interval in $n$. The results we need are

$$
B(d)=3d\quad(1\le d\le8),\qquad
B(d)\le3d-1\quad(d\ge9),\qquad
2\le B(d+1)-B(d)\le3\quad(d\ge1).
$$

Thus $B(15)=44$. For $9\le d\le15$ the bound on increments gives $B(d)\ge44-3(15-d)=3d-1$, so equality holds. Also $B(16)\ge46$. The least $1\le d<n$ making individual testing optimal consequently satisfies

$$
d_*(n)=
\begin{cases}
\lceil n/3\rceil & 2\le n\le26,\\
\lfloor n/3\rfloor+1 & 27\le n\le46.
\end{cases}
$$

The general implications are formalized as `endpoint_iff`, `optimal_of_endpoint` and `dStar_of_endpoint` in [Extension.lean](../../lean/Extension.lean). Here their premise at parameter 15 comes from the computation above. This argument does not determine all larger thresholds.
