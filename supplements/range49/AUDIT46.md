# Independent replay of the 46-item lower bound

The input is the list of reduced states in `proof46.cert`. With a C++17 compiler supporting signed 128-bit integers, run

```bash
bash run_audit46.sh
```

If the certificate is elsewhere, pass its path as the first argument, relative to the script directory or absolute. The script runs labelled minimax checks and malformed or incomplete certificate tests, then derives the lower bound from the unrestricted root. A nonzero exit status means the check failed.

To check the proof alone, run

```bash
c++ -std=c++17 -O3 audit46.cpp -o audit46
./audit46 proof46.cert
```

A second file argument selects a diagnostic mode that checks only the listed targets after validating the certificate. In ordinary single-file mode, the checker reconstructs the proof of $M(46,15)>43$ without invoking another verifier or reading an early cut list.

## What gets checked

Each input row lists $n,d,h$ and positive pool masks. The checker reads unsigned decimal fields strictly, rejects out-of-range masks and unreduced rows, and sorts the states by increasing height. A proved state can cover the same problem at any smaller budget. In the first stage the checker records a state only after proving it. Every recursive first-stage step spends at least one test.

An incidence pattern is used only to narrow the set of possible isomorphisms. A match requires a bijection of pool rows such that the two multisets of item incidence columns coincide. This determines a bijection of all constrained items. The free item count is determined by $n$. The implementation retains the full rows and compares keys by equality, even when hashes coincide.

The unrestricted root is checked by reconstructing the policy for linear families of pairs and triples in the finite-bound proof. For every proposed restriction, the code adds the positive mask or deletes all items of the complete negative query and reduces the resulting family directly. A forced defective decreases $n,d$ by one. An isolated positive pair decreases $n,d,h$ by one each. Pair compression requires that a good item remain. A test larger than the number of good items, and every extension of that test, has a predetermined positive answer.

The unrestricted traversal makes 4,414,679 calls and checks 790,816 states. The certificate replay expands 164,200 rows, visits 19,454,827 test masks and tries 1,070,599 further branch checks. Counting conventions and the routing of obligations differ from the two-stage verifier.

At each expanded certificate node the checker enumerates nonempty queries up to permutations inside identical incidence classes. Among disjoint triples it loops independently over the numbers $a,b$ of one-item and two-item intersections with $a+b\le k$. A full triple forces a positive answer. For nine triples there are 55 remaining shapes, including the one missing all nine. No other isomorphic components are exchanged in the query enumeration.

The checker computes local inclusion-exclusion counts for the negative branch. For each touched triple the negative factor is $2x+x^2$ or $x$, according to whether one or two items are tested. Subtracting the negative counts from the ordinary counts produces the positive counts on the external items, preserving every untouched triple as a separate weighted factor. Both counts refer to the same synchronized decision tree. A hard positive subquery also excludes its supersets. A hard negative branch alone never excludes supersets. Recursive restrictions apply to the exact layer and use only already proved states or direct bounds on nonempty problems.

## Fixed-point weights

The checker uses the same leaf inequalities as the finite-bound argument and the direct triple argument. It independently builds the tables, checks every price lies in $[0,40]$ and checks each rounded row. For the direct triple argument let $s=2^{30}$. Write $r$ for the current row, $p$ for the previous row, and $b$ for the row two stages earlier. The initial row is $s/(1-x^2)$, truncated at degree 15. At price $e$, put

$$
A=3x+3x^2+x^3,\quad B=5x^2+14x^3+14x^4+6x^5+x^6,
$$

$$
X=(40+e)Ap,\qquad
Y=((120-e)x+160x^2+(40+e)x^3)p.
$$

The checked coefficientwise inequalities are

$$
0\le40r\le X,\qquad
40(1+x)r\le Y+xX,\qquad
40r\le160(x+x^2)p,
$$

and $40r\le80Bb$ from the second stage onward. In particular, the preceding rounded coefficient of the current row enters the carry inequality. For the height-zero and height-one base case, the checker verifies $r_j\le s c_j$ whenever $c_j\le2$, where $c_j=[x^j]A^k/(1-x^2)$ is the ordinary same-parity count. The direct rows already include the same-parity sum. The other weights use the ordinary external parity sum.

For $n\le46$ the ordinary coefficients and all disjoint products are at most $2^{46}$. The signed inclusion-exclusion total before cancellation is bounded by $2^{26+46}$. A weighted component with at least three items costs at most a factor two over its ordinary counts. At most 15 such components are disjoint. Before rescaling, a product of two weight tables therefore uses at most $2^{60+46+15}$, within signed 128-bit range.


### Why the direct inequalities suffice

Use synchronization to obtain a tree identifying all admissible sets of the prescribed parity and size at most $d$. Write $F$ for the ordinary external count polynomial. We prove $[x^d]rF\le s2^h$ by induction on height. With no distinguished triples, this is the parity leaf count. At height at most one, at most two inputs are possible. Every contributing ordinary triple coefficient is then at most two, so the small-coefficient check applies. In larger trees a test disjoint from the distinguished triples splits the external count into the two branches, whose inductive bounds add.

When two labels of one triple are tested, restrict the positive branch to a hit on that pair. The ordinary factor for that triple becomes $2x+3x^2+x^3$. The bound $40r\le160(x+x^2)p\le80(2x+3x^2+x^3)p$ pays for the first test. When different triples are touched, retain a hit on one chosen label from either of two triples. The factor on these two triples is $A^2-(2x+x^2)^2=B$. Apply $40r\le80Bb$.

In the remaining case a single label of one triple is tested. Split $F=f+g$ according to whether the external part of the test misses or hits. Write $H=x(1+x)^2$. On the positive branch the factor on the touched triple and the exterior is $Hf+Ag$. On the negative branch the other two labels form an isolated positive pair. Compression removes a defective and leaves one free label, giving $x(1+x)f$ and saving another test. If the nonempty negative branch has no input with a remaining good item, its sole all-defective input and the compressed input each need zero tests. The budget $h-2$ is nonnegative. Hence

$$
[x^d]p(Hf+Ag)\le s2^{h-1},\qquad
[x^d]p x(1+x)f\le s2^{h-2}.
$$

If the test has no external label, use $40r\le160(x+x^2)p$. Otherwise adding a fixed tested external label to each missed external set gives an injection into the hits by upward closure. Thus $g\ge xf$ coefficientwise. The first two row inequalities imply

$$
(40r-Y)f\le (X-40r)xf\le (X-40r)g.
$$

Consequently $40rF\le Yf+Xg$. Its degree-$d$ coefficient is at most
$(40+e)s2^{h-1}+(80-2e)s2^{h-2}=40s2^h$ by the two branch bounds. This proof works directly with rounded rows because it uses only the checked inequalities.

## Regression checks

The test program solves labelled instances by minimax over all OR tests. It considers every family of at most three positive pools on two through five items and selected six-item families, including two isolated triples, a star and cycles. It checks that reduction preserves the claimed budget and that the checker cannot exclude a feasible tree at the optimum of the original labelled instance. Additional tests compare a triangular prism with the nonisomorphic graph $K_{3,3}$ having the same local overlap invariant, run all 720 relabellings of the prism, and compare negative counting polynomials on the 55 triple shapes against direct inclusion-exclusion. The shell tests also reject the four-item false pin certificate and an isolated-nine-triple row missing its proof.
