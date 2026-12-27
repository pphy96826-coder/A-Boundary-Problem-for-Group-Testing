# Adaptive OR group testing in Lean

This project uses **Lean 4.33.1** with its bundled standard library. It has no external packages. All proofs, including the finite certificates, are Lean source. Once Lean is installed, the proof build can run offline. Python, the C++ search code and the raw decision trees are unnecessary for that build.

## Build

Run from the directory containing `lakefile.toml`. These are cumulative entry points. Choose the last line for all results and the checker tests.

```sh
lake build +CoreProof
lake build +HHW
lake build +Complete
lake build +Research +Audit
```

The default `lake build` targets `HHW`. Reducing the number of threads with `export LEAN_NUM_THREADS=1` can help on a small machine. Some modules take several minutes. From a clean build of the final target one can also replay the compiled proof terms in a fresh environment.

```sh
lake env leanchecker --fresh -v Research
```

The replay uses the same Lean kernel. It is an additional consistency check. To inspect the main statements in an editor, open a file in this project containing

```lean
import Research
#check HHW.exact27_concrete
#check HHW.one_third_iff
#check HHW.dStar_through_46
#check HHW.Budget.total_even_iff
#print axioms HHW.one_third_iff
#print axioms HHW.through_fifteen_or_46
#print axioms HHW.Budget.least_budget_diagonal
```

The expected axioms for these theorems are `propext`, `Classical.choice` and `Quot.sound`. The finite computations use kernel reduction. No part of the proof invokes a native decision oracle or assumes the output of a search.

## What the statements mean

The arguments of `M n d` are the item count and then the known number of defectives. All claims about optimal individual testing assume `1 ≤ d < n`. A noiseless adaptive query asks whether a nonempty pool contains at least one defective. The task is exact recovery on every input of weight `d`, minimizing the maximum path length.

| Module | Theorems in namespace `HHW` | Meaning |
|---|---|---|
| `CoreProof` | `upper26`, `upper27`, `trees` | Strategies for (26,8), (27,9) and all d ≥ 9 on the diagonal |
| `Arithmetic` | `B_iff`, `recurrence`, `dStar_lower` | The threshold recurrence and bound for n ≥ 27 |
| `HHW` | `M_26_8`, `M_27_9`, `M_27_10`, `dStar_27` | Exact values 23, 25, 26 and 10 |
| `Complete` | `one_third_iff`, `smallest`, `through_nine` | Diagonal classification, minimality and classification through d = 9 |
| `Complete` | `split_equality`, `shifted_failure`, `triple_equality` | Counterexamples to Conjectures 2–4 of Leu (2008) |
| `Profile`, `Fan`, `Choice` | `Profile.optimal_constant`, `Profile.sharp_envelope`, `Profile.optimize` | Sharp affine bounds and an optimal starting point for a restricted counting argument |
| `Extension` | `B_ten`, `through_ten`, `dStar_through_31` | B(10) = 29 and the classification through d = 10 or n = 31 |
| `Next` | `B_eleven`, `through_eleven`, `dStar_through_34` | B(11) = 32 and the classification through d = 11 or n = 34 |
| `Scale`, `Further` | `Scale.notSolvable_34_11_31`, `B_twelve`, `dStar_through_37` | B(12) = 35 and the classification through d = 12 or n = 37 |
| `Scale37`, `Beyond.Thirteen` | `Scale.notSolvable_37_12_34`, `B_thirteen`, `dStar_through_40` | B(13) = 38 and the classification through d = 13 or n = 40 |
| `Scale40`, `Beyond.Fourteen` | `Scale.notSolvable_40_13_37`, `B_fourteen`, `dStar_through_43` | B(14) = 41 and the classification through d = 14 or n = 43 |
| `Scale43`, `Beyond.Fifteen` | `Scale.notSolvable_43_14_40`, `B_fifteen`, `dStar_through_46` | B(15) = 44 and the classification through d = 15 or n = 46 |
| `Beyond.Propagation`, `Beyond.Fifteen` | `first_strict_failure_after`, `fifteen_positive` | A first strict counterexample would have at least 47 items and 16 defectives. Every strict saving forces 15 positive large tests on one path |
| `Budget.Eight`, `Beyond.Allowance` | `Budget.eight`, `Budget.nine_cutoff`, `Budget.least_budget_diagonal` | The sharp total allowance for a one-test saving at n = 3d for d ≥ 9 |
| `Beyond.EvenCost` | `Budget.total_even_iff` | The total allowance that beats the pair cost at every n ≥ 3d with n − d even |
| `Budget.WidthEven`, `Budget.TripleRange` | `Budget.WidthEven.pair_optimal_iff`, `Budget.least_width_diagonal` | The fifteen even cases and the minimum width for a first saving when d ≥ 10 at n = 3d |
| `Beyond.FullWidth` | `Budget.width_diagonal`, `Budget.even_width_iff` | Least width for saving one test at n = 3d is four at d = 9 and three at every d ≥ 10 |
| `Beyond.FullWidth` | `Budget.WidthSparse.joint_eight`, `Budget.WidthSparse.ninth` | Width-three costs with two allowances for d ≤ 8 and with no allowance limit for d = 9 |
| `Beyond.FifteenCost` | `Budget.cutoff_fourteen` | Exact costs for all b ≤ 14 strictly below the defective count |
| `Budget.WidthSparse` | `Budget.WidthSparse.plus_four`, `Budget.WidthSparse.joint_seven` | A uniform construction at n = 3d+4 and the complete width-three cost with two allowances when d ≤ 7 |
| `Budget.Extra`, `Budget.ExtraSquarePoint` | `Budget.Extra.extra_tree_iff`, `Budget.Square.strict_cofinal`, `Budget.Square.point_iff` | The regime b = d+1, a sparse equivalent of the strict conjecture and a pointwise comparison |
| `Budget.JointTrim`, `Budget.WidthShortGap` | `Budget.shrink_to_goods`, `Budget.WidthSharp.gap_iff` | Arbitrary prior families with g good items need width at most max(1,g−1). This is sharp for g ≥ 3 |
| `TwoPeel`, `TwoClique`, `TwoMatching` | `TwoPeel.grow_iff`, `TwoClique.exact_height`, `TwoMatching.exact_height` | Two-good-item identification via a graph, including the identities used in the complexity proofs |
| `StarChain`, `StarPath`, `StarThird` | `Star.chain_iff_partition`, `Star.strict_three`, `Star.shifted_cross` | Restrictions on the first few queries in a potential strict counterexample |
| `Budget.TwoTwo`, `Budget.Three` | `Budget.Equal.TwoTwo.two_tree_iff`, `Budget.Equal.Three.three_tree_iff` | Exact costs for all population sizes at b = d = 2 and b = d = 3 |
| `Beyond.Window`, `Budget.ExtraWindow` | `Window.length_iff`, `Window.recover` | A difference across w items in the preceding defective layer detects the threshold for every instance exactly when w ≥ 4 |
| `Budget.ExtraTriangle` | `Budget.Square.strict_triangle` | The local criterion for the strict conjecture can be sampled at triangular numbers |
| `Beyond.Tail`, `Budget.WidthShift` | `Budget.PairTail.uniform`, `Budget.PairTail.six_iff` | A uniform upper bound for d ≥ 8 and exactly six instances with optimal singleton-and-pair cost for n ≥ 3d + 4 |
| `Budget.PlusFiveLower` | `Budget.Equal.PlusFive.implies_boundary`, `Budget.Equal.PlusFive.through_eight` | A cost of 3d at (3d+5,d) with d large tests implies a saving on the diagonal with d−1 large tests, for d ≥ 2 |
| `Beyond.Flats` | `eight_through_35`, `nine_through_32` | Exact unrestricted costs through 35 items with eight defectives and through 32 with nine |
| `StarFourth`, `StarMatching` | `Star.fourth_pair`, `Star.schedule_iff` | Further restrictions on openings and a criterion for scheduling pairs |
| `Budget.RainbowTerminal`, `Budget.RainbowLinearGap` | `ExactPairs.graph_exact_iff`, `ExactPairs.linear_gap_32` | A sharp condition on one of the graph bounds and a linear gap for mandatory pairs |
| `Budget.RainbowNearFormula` | `ExactPairs.up_to_23`, `ExactPairs.through_thrice`, `ExactPairs.through_96` | For mandatory physical pairs and g ≥ 2, exact costs for g ≤ 23, d ≤ 3g or n ≤ 96 |
| `Further` | `extend_endpoint`, `first_strict_failure` | Consequences of one more endpoint and the shape of a possible first failure below the diagonal |
| `Synchronization` | `Synchronization.common_iff`, `Synchronization.parity_first_counts` | One tree for all smaller layers, with at most one bit unresolved, and lower bounds at a prescribed first query |
| `ParityMax`, `ParityChoice`, `ParityGraph` | `ParityMax.maximum_sparse`, `ParityChoice.optimize`, `ParityGraph.strict_improvement` | Extremal and optimized counts, including the 13-item separation |
| `TwoGood` | `TwoGood.individual_iff` | Criterion for arbitrary side information with exactly two good items |
| `Budget.Verify`, `Budget.Marked` | `Budget.exact_formula`, `Budget.strict_iff`, `Budget.joint_path` | Exact formula for d above a pathwise allowance of tests of size at least three, and simultaneous path bounds |
| `Single.Plateau` | `Single.C_step`, `Single.strict_tail_iff`, `Single.continue_large` | One known positive pool and tests for the next boundary increment |
| `Budget.CapGrowth` | `Budget.five27`, `Budget.four27`, `Budget.capped_region` | Two width and budget combinations for the 27-item example and their propagation |
| `Beyond.Unit`, `Beyond.Even` | `Budget.Last.one_change`, `Budget.nine_to_twelve` | A one-item bound for the effect of an additional large test, and exact costs for 9 to 12 large tests with more defectives than the allowance |
| `Budget.Equal` | `Budget.Equal.critical_tree_iff`, `Budget.Equal.fourteen_gap` | Exact large-population formula at b = d and a sharpness example |
| `Budget.PairOptimal` | `ExactPairs.line_eq_iff`, `ExactPairs.first_line_gap` | Optimal value within the grouping construction. The unrestricted pair-only value at (37,25) is 68 by `ExactPairs.exact_37_25` |
| `Budget.PairShadowGeneral`, `Multi.Deepest` | `Budget.Shadow.unrestricted`, `Clique.Multi.deepest_cover` | Identification on upper shadows and coverage on a deepest path of a pruned tree |
| `ThreeExact` | `ThreeExact.individual_iff`, `ThreeExact.pools_individual` | A recursive criterion for arbitrary prior information with exactly three good items |
| `Beyond.Charge` | `Budget.charge_transfer`, `Budget.nine_cutoff_of_checks` | Implications of two explicit finite hypotheses about (26,8) |
| `Budget.PairResult`, `Budget.PairRegions` | `ExactPairs.conjecture_iff`, `ExactPairs.smallest`, `ExactPairs.through_two_explicit` | Physical queries of size exactly two, including the full range of Conjecture 4.4 of Cariolaro, Shen and Zhang |
| `PairGraph`, `Hypergraph`, `ThreeGood` | `PairGraph.individual_iff`, `Hypergraph.individual_iff`, `ThreeGood.individual_pools` | Individual optimality with prior positive pools |
| `Clique.Classification`, `Multi.Expansion` | `Clique.all_labels_iff`, `Clique.Multi.expansion_iff` | Replacing labels by blocks with at most one good item |
| `Extension` | `strict_classification_iff` | A reduction of the strict version to infinitely many lower bounds. This theorem leaves that version open. |

The module `Leu` also proves a classification of the shifted diagonal in `HHW.Leu.shifted_iff` and the simultaneous characterization of two-item increments in `HHW.Leu.moving_triple_iff`.

## Reading the resource bounds

A width limit applies to every individual pool. The total allowance counts all tests of size at least three on a feasible path. A positive allowance counts only the positive answers among those tests. The two finite premises in `Beyond.Charge` have proofs `Budget.eight` and `Budget.nine26`. The module `Beyond.Allowance` uses both and has no extra hypothesis. Its 26-item lower certificate is described in the [Chinese audit guide](Budget/Eight.zh-CN.md).

The [22,107-row certificate](Budget/WidthThree.zh-CN.md) proves the width-three exclusion at (26,8) without a numerical premise. Its independent audit is `python3 -B width_three_audit.py`. For the new unrestricted lower bound, see [the 43-item certificate](Scale43/README.zh-CN.md). The script `python3 -B ../paper/audit_weighted.py` checks its 3,852 weighted terminal inequalities from the full repository checkout.

Some other implications explicitly take numerical hypotheses, including the positive-only exclusion at (26,8), the limits on the number of triples at (29,9) and the joint exclusions at width four. Their standalone C++ checks are described with the supplementary papers. Inspect the theorem types with `#check`. A theorem can use only standard axioms while still taking a premise. The independent raw-tree statistics, complexity reductions and supplementary paper results beyond the quoted theorem ranges are separate from the Lean build.

In the fixed-pair model even an apparent singleton must be implemented using two distinct original items.

## Where to audit the proof

1. Read `Model.lean` and `Concrete.lean` first. The latter relates decision trees on masks to actual nonempty pools and Boolean vectors. `HHW.exact27_concrete` states both directions of the height 25 result directly in terms of such trees.
2. `Upper/Program.lean` proves the soundness of local strategy instructions. `Upper/Proof/` and `Upper/Certified.lean` prove all 474 fragments and 623 composition steps of the 26-item strategy.
3. `Lower/` proves the lower-bound rules and checks 696 rows for the exact values near n = 27. `Boundary/Rows/` supplies another 3,804 rows for the smaller cases. `Longer/Ten.lean` concludes the extra lower bound at (28,9). The roots at 31 and 34 items are in `Longer/Eleven.lean` and `Scale.lean`. The latter uses 966 rows, with a packed difference calculation in `Scale/Dynamic.lean`. `Scale37.lean` proves the bound for (37,12) using 4,958 rows, of which 996 invoke earlier results. Its checked binomial table in `Scale37/Range.lean` uses 48-bit columns. The proof at 40 items includes 5,143 rows. These lower bounds allow arbitrary tests. At 43 items, 14,655 rows include 3,852 weighted terminals.
4. `Monotone.lean`, `BoundaryRule.lean` and `Consequences.lean` prove the structural arguments. The unrestricted classification uses the verified certificates in the final modules.
5. `Audit.lean` and `Lower/Audit.lean` contain test cases, including malformed witnesses and false leaves.

### Optional cross-checks

Using Python 3.10 or later with its standard library, run

```sh
python3 boundary_audit.py
python3 boundary_audit.py --row 3684
python3 longer_audit.py
python3 tools/compare.py
```

The first command checks the complete small-case certificate using an independent decoding of the Lean source. The second displays the critical (23,7) row. The third also checks the rows for 28 and 31 items, using direct inclusion-exclusion. The last regenerates 16 upper and lower proof files from the raw tree and table in a temporary directory and compares the bytes. It requires the sibling `certificates/` folder, or the path to those files via `--certificates PATH`.

### Optional regeneration of the two budget witnesses

From this directory inside the full repository, run

```sh
temporary=$(mktemp -d)
python3 -B tools/generate_nine.py ../supplements/budget/nine/strategy.tree.gz ../supplements/budget/nine/combined.tree.gz --output "$temporary"
for source in "$temporary"/*.lean; do
  cmp "$source" "Budget/$(basename "$source")" || exit 1
done
```

This reproduces 17 files. The proof terms can simplify subtrees. The raw-tree statistics in the supplementary note refer to the separately audited serialized trees. Lean verifies upper bounds on the largest pool and the total number of large pools on one path. The independent C++ audit also counts positive large tests.

### Further certificates

The command `python3 -B budget_eight_audit.py` independently checks 12,209 rows of the budget-eight proof, using earlier boundary stamps as premises. The kernel proof itself checks all dependencies. The following commands regenerate the 29-item triple programs when the repository certificates are present.

```sh
temporary=$(mktemp -d)
python3 -B tools/generate_triples.py ../supplements/width/triples/strategy.tree.gz --output "$temporary"
for f in "$temporary"/*.lean; do
  cmp "$f" "Budget/$(basename "$f")" || exit 1
done
```
