# Independent replay of the large-pool bounds

**pphy96826-coder**

Run `sh run.sh` here with a C++17 compiler, Python 3, gzip and standard
shell tools. The script builds in a temporary directory and deletes its
scratch files at exit. The argument `sh run.sh /path/to/nine` selects a
different copy of the proof directory. No network or external data are
needed.

The two checks here are separate implementations of the certificate
verification. They use the mathematical reductions in the parent note.
They are finite computer-assisted proofs outside the Lean kernel.

## Upper bounds

`forward.cpp` scans the raw tree backwards to find the index of each
positive child. It then enumerates integers of weight eight or nine in
increasing order. Each candidate follows its own path. In each copy of
the tree no two candidates may reach the same leaf. On the negative
opening branch of the 27-item instance, 24 singleton tests determine the
25 remaining items using the known defect count. The first pass records
which answers occur in the restricted copy, where item 16 is suppressed.
The second pass skips deterministic tests and checks the actual charges.

| Tree | Items | Height | Maximum pool size | Maximum large tests | Inputs attaining it | Inputs with nine positive large tests |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `strategy.tree.gz` | 26 | 23 | 5 | 9 | 27,391 | 4,527 |
| `strategy.tree.gz` | 27 | 25 | 5 | 9 | 39,233 | 7,716 |
| `combined.tree.gz` | 26 | 23 | 4 | 10 | 3,818 | 6,402 |
| `combined.tree.gz` | 27 | 25 | 4 | 10 | 5,634 | 10,568 |

A large test contains at least three items. Both witnesses have maximum
positive large-test count nine.

## Lower bounds

`extract.py` adds a print statement to a temporary copy of the search.
Each row gives a phase indicator, the four integers $n,d,h,b$, and three
length-prefixed lists of masks. They are the current clauses, suggested
positive child tests, and suggested negative child tests. Each row
contains only suggestions for a state. Neither branch sizes, claimed
bounds, search cutoffs, nor status bits are accepted as evidence.

`replay.cpp` starts at the required roots. It independently rebuilds
the family represented by each row, including the reductions for fixed
coordinates, isolated positive pairs and redundant positive pools.
A signed suggestion has to pass recursive verification on the exact
child instance. The checker then enumerates all test orbits and demands
that each splitting query be ruled out. A positive obstruction covers
supersets. A negative obstruction covers subsets whose negative branch
has no larger budget. The other exclusions come from pinning defectives
or exceeding binary leaf capacity. The disjoint-pool argument tries
every possible uncompressed pool and computes the effect of fixing a
member in each surviving pool separately.

The preliminary phase checks the eight unrestricted boundary roots.
The next phase tests $(26,8)$ at height 23 with budget eight and only
positive outcomes of large pools charged. A budget of zero still forbids
every splitting large query because such a query has a nonempty
positive branch. The budget is unchanged on a negative outcome. The
root obstruction also excludes a total budget of eight.

The last phase uses width at most four and charges both outcomes
of a large test. It excludes height 23 with budget nine. The replay
computes an ordinary lower bound by examining each feasible first-test
size from one through four. For a size $k$ with remaining budget $b'$,
the negative child contains the ordinary instance on $n-k$ items
whenever feasible. A positive singleton fixes a defective. Any larger
positive test contains the positive-pair restriction. The width bound
survives restriction and compression. The parent guide gives the
argument transferring the root obstruction to $(27,9)$.

For this phase a transversal of size $d-1$ leaves a full one-defective
instance after its items are fixed defective. The checker tries all
one-element deletions in each enumerated candidate to find such
transversals. When at most six levels remain, it can prove an obstruction
directly using at most 64 rows. Each item gives a mask of the rows
containing it. Every possible query then gives a union of at most four
masks, or at most two if the budget is zero. The recursive check tries
each union, ignoring repeated individual columns and unions that exceed binary leaf
capacity. A partial union at half capacity needs no larger union since
adding a new row would overflow. There is no search-effort cutoff in
this terminal verifier.

| Phase | Rows used | Calls including cache hits | Restrictions | Leaf capacity | Fixed-coordinate reductions |
| --- | ---: | ---: | ---: | ---: | ---: |
| Unrestricted boundary | 56,055 | 418,532 | 0 | 33,443 | 0 |
| Eight positive large tests | 799,591 | 16,349,547 | 2,211,927 | 175,087 | 378,743 |
| Width four, nine large tests | 170,390 | 1,828,613 | 168,402 | 55,968 | 471 |

The width-four replay also performs 90,968 direct terminal checks.
All counts are diagnostics for this choice of hints. The check fails if
a needed row is unavailable or any test is left uncovered.
