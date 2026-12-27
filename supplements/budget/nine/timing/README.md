# An ordered witness and additive prices

**pphy96826-coder**

A large test contains three or four items. Only answers to large tests
are recorded, in chronological order. Suppose $n\ge 3d$, $d\ge10$ and
$n-d$ is even, or let $(n,d)$ be one of $(26,8),(27,9),(29,9)$.
All strategies below are correct adaptive OR trees of width at most
four and height strictly less than

$$
A(n,d)=\min\{n-1,\lfloor(n+3d)/2\rfloor-1\}.
$$

The witness has at most ten large tests per path. **Whenever there
are ten, the ninth is negative.** The first eight answers may vary.
This condition is preserved by deleting arbitrary answers. In fact,
deleting even one answer from a ten-answer record produces a record
of length at most nine.

## Additive prices

Charge $\alpha\ge0$ for each large positive. A large negative costs
$c_k$ when exactly $k$ large positives follow it. Assume
$0\le c_k\le\alpha$ for every $k$. Sum the prices on the path, and
take the worst feasible input. The prices may depend on the entire
record, so this is a retrospective measure of a strategy.

In a **pruned** tree both answers to each query are possible at
that node. Among pruned trees the least worst-case cost is exactly

$$
U=\max\{9\alpha+c_1,\ 8\alpha+2c_0\}.
$$

The same exact value holds if the only extra requirement is a limit
of ten large tests per path. For **arbitrary** trees allowing forced
tests, the optimum $V$ satisfies

$$
\max\{9\alpha+c_1,\ \min(8\alpha+2c_0,9\alpha+2c_1)\}
\le V\le U.
$$

Consequently $V=U$ whenever $2c_0\le\alpha+2c_1$. The displayed
interval alone does not establish equality in the complementary case.

## Lower bounds

If a feasible path has ten or more large positive answers, its
cost is at least $10\alpha\ge U$. Otherwise every path has at most
nine. Temporarily delete forced tests from the tree. Apply the
[last-pair obstruction](../lastpair/) to this pruned tree to obtain
the subsequence $+^8-+$. All nine large positives on this path
survive in the original tree. There is no room for an additional
large positive, so the displayed negative costs $c_1$ there.
This proves the lower bound $9\alpha+c_1$ for the original tree.

At the final displayed positive query, take the other answer. This
is possible since the query survived pruning. The two inputs agree
up to that query, including any original forced tests. There are
eight preceding positive large answers, and both displayed negatives
are after the eighth. If the original tree is pruned, continue with
a negative at every subsequent large query. This gives an input on
which both negatives cost $c_0$. The same conclusion follows under
the ten-test limit because ten large tests have already occurred.

In an arbitrary original tree, there are either zero or one additional
large positives on a continuation. In the first case both negatives
cost $c_0$. In the second both cost $c_1$ and there are now nine
positive charges. Taking the smaller of the two bounds gives the
stated interval. This argument uses pruning to find a branching point
without comparing a path's cost before and after pruning.

The distinction matters. Appending a forced large positive after
$+^8--$ changes the cost from $8\alpha+2c_0$ to $9\alpha+2c_1$.
It can lower the cost when $2c_0>\alpha+2c_1$. Whether an extra test
fits the height bound on all required paths is a separate question.

## Upper bound

The supplied tree has height 23 on $(26,8)$ and lifts to height 25 on
$(27,9)$. The [pair extension](../samepath/#sharpness) uses only small
tests and restrictions of earlier trees, so the condition on the ninth
answer is preserved. Propagating the diagonal and adding pairs gives
height at most $A-1$ in the stated range. Forced nodes can be removed
throughout because the record condition is preserved by deletion.

On a path with at most nine large tests the cost is at most $9\alpha$.
For a ten-answer path the first eight answers cost at most $8\alpha$.
The last two give either $c_1+\alpha$ or $2c_0$. Thus the witness
attains the upper bound simultaneously for every allowed price list.

## Verification

Run `sh run.sh` in this directory with C++17, Python 3 and gzip. The
optional first argument supplies the directory containing `audit.cpp`
and `independent/forward.cpp`. The script instruments temporary copies
of both. The recursive verifier checks the penultimate bit of each
complete ten-answer word, while the forward simulator records the last
two answers on every input. Both give the following totals.

| Instance | Height | Inputs | Ten answers ending $--$ | Ten answers ending $-+$ |
| --- | ---: | ---: | ---: | ---: |
| $(26,8)$ | 23 | 1,562,275 | 1,685 | 1,629 |
| $(27,9)$ | 25 | 4,686,825 | 2,477 | 2,502 |

The SHA-256 digest of `ninth.tree.gz` is
`cdc3e5fada1c85b7da212f3a8458995d2fbda10a9cc2a760d20a7114af01c474`.
For the raw preorder it is
`258356ea81d99e10bac2aae0807d12a256447ebc5c16fe66fc304a2146786bfd`.

## Lean verification

In `Budget.TimingExact` the upper witness and its propagation use no
external premise. The kernel checks 65 new program blocks and 122
links. The compressed tree is verified independently of the two C++
audits. The counter starts at ten and drops by one on each large test,
except that a positive at counter two spends both remaining units.
This forces the ninth answer to be negative whenever the tenth test
is reached. The positive branch of an earlier certificate provides a
seven-defective seed with total allowance nine for the pair extension.

In namespace `HHW.Budget.FirstNegative.Timing`, `timed26`,
`timed_upper` and `price_upper` are unconditional. The lower results
`price_exact` and `price_all` take the explicit finite premise
`LastEndpoint`. The Lean price statements use nonnegative integers.
Scaling by a common denominator gives rational prices. For fixed
instances the real case also follows by continuity, since only finitely
many answer words of bounded length can occur.

To regenerate the witness, run from the repository root

```sh
cd lean
base=../supplements/budget/nine
python3 tools/generate_timing.py "$base/strategy.tree.gz" \
  "$base/combined.tree.gz" "$base/timing/ninth.tree.gz"
lake build Budget.TimingExact
```
