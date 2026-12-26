import Further
import TwoGood
import Leu
import ParityChoice
import ParityMax
import ParityGraph
import Budget.Verify
import Budget.Marked
import Budget.PairDense
import Clique.Classification
import Clique.Singleton
import GraphExact
import Hypergraph
import ThreeExact
import FourGood
import Multi.Deepest
import Clique.Schedule
import Clique.Width
import Budget.PairOptimal
import Beyond.Thirteen
import Budget.PairShadowGeneral
import Single.Plateau
import Beyond.Unit
import Beyond.Even
import Budget.Equal
import Budget.CapGrowth

/-! Unified entry point for the mathematical results. For additional
    regression tests on the checkers, build Audit separately. -/

#print axioms HHW.one_third_iff
#print axioms HHW.exact27_concrete
#print axioms HHW.dStar_through_34
#print axioms HHW.Leu.shifted_iff
#print axioms HHW.Leu.moving_triple_iff
#print axioms HHW.Synchronization.common_iff
#print axioms HHW.Synchronization.parity_first_counts
#print axioms HHW.ParityChoice.optimize
#print axioms HHW.ParityChoice.strict_example
#print axioms HHW.ParityMax.maximum_sparse
#print axioms HHW.ParityMax.maximum_free
#print axioms HHW.ParityMax.unrestricted
#print axioms HHW.ParityGraph.strict_improvement
#print axioms HHW.dStar_through_37
#print axioms HHW.first_strict_failure
#print axioms HHW.TwoGood.individual_iff
#print axioms HHW.Budget.exact_formula
#print axioms HHW.Budget.strict_iff
#print axioms HHW.Budget.twelve_positive
#print axioms HHW.ExactPairs.half
#print axioms HHW.ExactPairs.smallest
#print axioms HHW.ExactPairs.conjecture_iff
#print axioms HHW.Clique.all_labels_iff
#print axioms HHW.PairGraph.individual_iff
#print axioms HHW.ParityGraph.exact_height
#print axioms HHW.Hypergraph.individual_iff
#print axioms HHW.Clique.Singleton.pair_failure
#print axioms HHW.ExactPairs.odd
#print axioms HHW.ExactPairs.turan_lower
#print axioms HHW.ThreeGood.individual_pools
#print axioms HHW.Clique.Multi.expansion_iff
#print axioms HHW.Clique.schedule_iff
#print axioms HHW.Clique.Width.realizable_iff
#print axioms HHW.ExactPairs.shadow_lower
#print axioms HHW.ExactPairs.through_two_explicit
#print axioms HHW.Budget.nine_cutoff_of_checks
#print axioms HHW.B_thirteen
#print axioms HHW.dStar_through_40
#print axioms HHW.thirteen_positive
#print axioms HHW.first_strict_failure_after
#print axioms HHW.ExactPairs.through_36
#print axioms HHW.ExactPairs.twice
#print axioms HHW.Budget.Shadow.unrestricted
#print axioms HHW.Clique.Multi.covered_minimax
#print axioms HHW.Single.C_step
#print axioms HHW.Single.three_at
#print axioms HHW.Single.q_infinite_iff_three
#print axioms HHW.ExactPairs.line_eq_iff
#print axioms HHW.ExactPairs.first_line_gap
#print axioms HHW.Single.local_iff
#print axioms HHW.Single.four_plateau
#print axioms HHW.Budget.Last.one_change
#print axioms HHW.Budget.Last.deficit_step
#print axioms HHW.Budget.five27
#print axioms HHW.Budget.four27
#print axioms HHW.Budget.nine_to_twelve
#print axioms HHW.Budget.least_budget_even_of_check
#print axioms HHW.Single.three_second
#print axioms HHW.Single.strict_tail_iff
#print axioms HHW.Budget.Equal.critical_tree_iff
#print axioms HHW.Budget.Equal.marked_iff
#print axioms HHW.Budget.Equal.projected_lower
#print axioms HHW.Budget.Equal.fourteen_iff
#print axioms HHW.Single.continue_large
#print axioms HHW.Single.three_plateau
#print axioms HHW.Clique.Multi.deepest_path
#print axioms HHW.Clique.Multi.deepest_cover
#print axioms HHW.ThreeExact.individual_iff
#print axioms HHW.ThreeExact.pools_individual
#print axioms HHW.Budget.capped_region
#print axioms HHW.Budget.capped_diagonal
#print axioms HHW.Budget.capped_strict
#print axioms HHW.FourGood.optimal
#print axioms HHW.FourGood.no_singleton
