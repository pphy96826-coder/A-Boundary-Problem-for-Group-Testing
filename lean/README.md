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
#check HHW.dStar_through_40
#print axioms HHW.one_third_iff
#print axioms HHW.through_thirteen_or_40
```

The expected axioms for these two theorems are `propext`, `Classical.choice` and `Quot.sound`. The finite computations use kernel reduction. No part of the proof invokes a native decision oracle or assumes the output of a search.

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
| `Beyond.Propagation`, `Beyond.Thirteen` | `first_strict_failure_after`, `thirteen_positive` | A first strict counterexample would have at least 41 items and 14 defectives. Every strict saving forces thirteen positive large tests on one path |
| `Further` | `extend_endpoint`, `first_strict_failure` | Consequences of one more endpoint and the shape of a possible first failure below the diagonal |
| `Synchronization` | `Synchronization.common_iff`, `Synchronization.parity_first_counts` | One tree for all smaller layers, with at most one bit unresolved, and lower bounds at a prescribed first query |
| `ParityMax`, `ParityChoice`, `ParityGraph` | `ParityMax.maximum_sparse`, `ParityChoice.optimize`, `ParityGraph.strict_improvement` | Extremal and optimized counts, including the 13-item separation |
| `TwoGood` | `TwoGood.individual_iff` | Criterion for arbitrary side information with exactly two good items |
| `Budget.Verify`, `Budget.Marked` | `Budget.exact_formula`, `Budget.strict_iff`, `Budget.joint_path` | Exact formula for d above a pathwise allowance of tests of size at least three, and simultaneous path bounds |
| `Single.Plateau` | `Single.C_step`, `Single.strict_tail_iff`, `Single.continue_large` | One known positive pool and tests for the next boundary increment |
| `Budget.CapGrowth` | `Budget.five27`, `Budget.four27`, `Budget.capped_region` | Two width and budget combinations for the 27-item example and their propagation |
| `Beyond.Unit`, `Beyond.Even` | `Budget.Last.one_change`, `Budget.nine_to_twelve` | A one-item bound for the effect of an additional large test, and exact costs for 9 to 12 large tests with more defectives than the allowance |
| `Budget.Equal` | `Budget.Equal.critical_tree_iff`, `Budget.Equal.fourteen_gap` | Exact large-population formula at b = d and a sharpness example |
| `Budget.PairOptimal` | `ExactPairs.line_eq_iff`, `ExactPairs.first_line_gap` | Optimal value within the grouping construction, including bounds of 67 and 68 for (37,25) |
| `Budget.PairShadowGeneral`, `Multi.Deepest` | `Budget.Shadow.unrestricted`, `Clique.Multi.deepest_cover` | Identification on upper shadows and coverage on a deepest path of a pruned tree |
| `ThreeExact` | `ThreeExact.individual_iff`, `ThreeExact.pools_individual` | A recursive criterion for arbitrary prior information with exactly three good items |
| `Beyond.Charge` | `Budget.charge_transfer`, `Budget.nine_cutoff_of_checks` | Implications of two explicit finite hypotheses about (26,8) |
| `Budget.PairResult`, `Budget.PairRegions` | `ExactPairs.conjecture_iff`, `ExactPairs.smallest`, `ExactPairs.through_two_explicit` | Physical queries of size exactly two, including the full range of Conjecture 4.4 of Cariolaro, Shen and Zhang |
| `PairGraph`, `Hypergraph`, `ThreeGood` | `PairGraph.individual_iff`, `Hypergraph.individual_iff`, `ThreeGood.individual_pools` | Individual optimality with prior positive pools |
| `Clique.Classification`, `Multi.Expansion` | `Clique.all_labels_iff`, `Clique.Multi.expansion_iff` | Replacing labels by blocks with at most one good item |
| `Extension` | `strict_classification_iff` | A reduction of the strict version to infinitely many lower bounds. This theorem leaves that version open. |

The module `Leu` also proves a classification of the shifted diagonal in `HHW.Leu.shifted_iff` and the simultaneous characterization of two-item increments in `HHW.Leu.moving_triple_iff`.

The budget parameter is separate from a cap on the size of an individual pool. `Beyond.Charge` gives a conditional implication using two finite checks. The upper hypothesis is proved by `Budget.nine26`. The finite lower check is separate. Neither check is assumed for `Budget.exact_formula`, `HHW.dStar_through_40` or the unrestricted classification. In the fixed-pair model even an apparent singleton must be implemented using two distinct original items.

## Where to audit the proof

1. Read `Model.lean` and `Concrete.lean` first. The latter relates decision trees on masks to actual nonempty pools and Boolean vectors. `HHW.exact27_concrete` states both directions of the height 25 result directly in terms of such trees.
2. `Upper/Program.lean` proves the soundness of local strategy instructions. `Upper/Proof/` and `Upper/Certified.lean` prove all 474 fragments and 623 composition steps of the 26-item strategy.
3. `Lower/` proves the lower-bound rules and checks 696 rows for the exact values near n = 27. `Boundary/Rows/` supplies another 3,804 rows for the smaller cases. `Longer/Ten.lean` concludes the extra lower bound at (28,9). The roots at 31 and 34 items are in `Longer/Eleven.lean` and `Scale.lean`. The latter uses 966 rows, with a packed difference calculation in `Scale/Dynamic.lean`. `Scale37.lean` proves the bound for (37,12) using 4,958 rows, of which 996 invoke earlier results. Its checked binomial table in `Scale37/Range.lean` uses 48-bit columns. The lower bounds allow arbitrary tests.
4. `Monotone.lean`, `BoundaryRule.lean` and `Consequences.lean` prove the structural arguments. The premises of the conditional results are discharged in the final modules.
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
