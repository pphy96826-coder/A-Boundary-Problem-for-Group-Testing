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
import Beyond.Fourteen
import Budget.CapLower
import Budget.JointExact
import Budget.PositiveEight
import Budget.SamePath
import Multi.Private
import StarExact
import Budget.PairShadowShift
import Budget.EqualLayer
import DistinguishedPair
import Multi.Physical
import Budget.JointTrim
import Budget.FirstNegativeExact
import Multi.Edges
import OmittedCore
import StarChain
import ShrinkPool
import TwoPeel
import Budget.Extra
import Budget.LastPair
import Budget.WidthSharp
import Budget.WidthEven
import Budget.Affine
import StarPath
import TwoClique
import Budget.TwoTwo
import Budget.ExtraSquare
import Budget.RainbowResult
import Budget.ScheduleExact
import Budget.TripleRange
import Budget.RainbowFormula
import Budget.WidthShort
import TwoMatching
import Beyond.Allowance
import Budget.WidthShortGap
import Beyond.EvenCost
import Budget.ExtraSquarePoint
import StarThird
import Budget.WidthGreedy
import Budget.Three
import Budget.WidthBinomial
import Budget.WidthSingle
import Budget.CompactTriples
import Budget.ExtraLocal
import Budget.RainbowNearFormula
import Budget.TimingBand
import Beyond.Odd
import Odd27
import Odd30
import StarDescent
import Budget.ExtraTriangle
import Budget.RainbowJointFormula
import Budget.RainbowCanonical
import Budget.WidthSparseCost
import Beyond.Six
import Budget.ExtraWindow
import Odd9
import Beyond.Window
import Budget.RainbowTerminal
import Budget.RainbowLinearGap
import Beyond.Tail
import Budget.PlusFiveLower
import ScaleKP.KDirect
import OddTri
import Odd8
import Beyond.Third
import StarMatching
import StarFourth
import Beyond.Flats
import Beyond.Fifteen
import Beyond.FifteenCost
import Beyond.FullWidth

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
#print axioms HHW.B_fourteen
#print axioms HHW.through_fourteen_or_43
#print axioms HHW.dStar_through_43
#print axioms HHW.fourteen_positive
#print axioms HHW.budget_through_thirteen
#print axioms HHW.Budget.four_diagonal_of_check
#print axioms HHW.Budget.four_shifted_of_check
#print axioms HHW.Budget.Joint.exact_iff
#print axioms HHW.Budget.positive_only_iff
#print axioms HHW.Budget.joint_even_of_checks
#print axioms HHW.Budget.joint_diagonal_of_checks
#print axioms HHW.Budget.joint_shifted_of_checks
#print axioms HHW.Budget.SamePath.force
#print axioms HHW.Clique.Multi.swap_bound
#print axioms HHW.Clique.Multi.private_minimax
#print axioms HHW.Star.checkExchange_iff
#print axioms HHW.Star.realizations_iff
#print axioms HHW.Star.delete_exchange_checked
#print axioms HHW.Budget.Shadow.Cycles.shifted_iff
#print axioms HHW.Budget.Equal.fifth_lower
#print axioms HHW.Budget.Equal.finite_interval
#print axioms HHW.DistinguishedPair.individual_iff
#print axioms HHW.DistinguishedPair.every_good_count
#print axioms HHW.Budget.Joint.exact_formula
#print axioms HHW.Budget.positive_exact_formula
#print axioms HHW.Budget.Joint.Last.change
#print axioms HHW.Budget.Joint.Last.deficit_change
#print axioms HHW.Budget.Joint.truncate_effective
#print axioms HHW.Budget.positive_effective
#print axioms HHW.Budget.FirstNegative.common_path
#print axioms HHW.Budget.FirstNegative.nineteen_through_twenty_seven
#print axioms HHW.Budget.FirstNegative.exact_even
#print axioms HHW.Clique.Multi.universal_on_iff
#print axioms HHW.Clique.Multi.physical_full_iff
#print axioms HHW.Clique.Multi.edge_physical_iff
#print axioms HHW.Clique.Multi.realize_graph
#print axioms HHW.OmittedCore.sparse_open
#print axioms HHW.OmittedCore.dense
#print axioms HHW.Star.block_tree_iff
#print axioms HHW.Star.chain_iff_partition
#print axioms HHW.ShrinkPool.shrink
#print axioms HHW.Budget.shrink_to_goods
#print axioms HHW.Budget.singletons_of_two
#print axioms HHW.TwoPeel.grow_iff
#print axioms HHW.Budget.Extra.extra_tree_iff
#print axioms HHW.Budget.Extra.translation
#print axioms HHW.Budget.Extra.no_constant
#print axioms HHW.Budget.FirstNegative.ten_or_pattern
#print axioms HHW.Budget.FirstNegative.last_exact
#print axioms HHW.Budget.WidthSharp.exact_iff
#print axioms HHW.Budget.WidthSharp.width_iff
#print axioms HHW.Budget.WidthSharp.sharp
#print axioms HHW.Budget.WidthEven.improve_iff
#print axioms HHW.Budget.WidthEven.pair_optimal_iff
#print axioms HHW.Budget.WidthEven.plus_four
#print axioms HHW.Budget.WidthEven.four_iff
#print axioms HHW.Budget.WidthEven.width_iff_of_checks
#print axioms HHW.Budget.Equal.Affine.eight_lower
#print axioms HHW.Budget.Equal.Affine.extend_iff
#print axioms HHW.Star.Trace.shifted
#print axioms HHW.Star.Trace.strict
#print axioms HHW.Star.strict_three
#print axioms HHW.TwoClique.exact_height
#print axioms HHW.Budget.Equal.TwoTwo.two_tree_iff
#print axioms HHW.Budget.Square.strict_all
#print axioms HHW.Budget.Square.strict_cofinal
#print axioms HHW.ExactPairs.no_67
#print axioms HHW.ExactPairs.exact_37_25
#print axioms HHW.Budget.FirstNegative.schedule_exact
#print axioms HHW.Budget.FirstNegative.schedule_height
#print axioms HHW.Budget.triple29
#print axioms HHW.Budget.triple30
#print axioms HHW.Budget.triple_region
#print axioms HHW.Budget.least_width_even
#print axioms HHW.Budget.least_width_diagonal
#print axioms HHW.Budget.least_width_shifted
#print axioms HHW.TwoMatching.exact_height
#print axioms HHW.Budget.WidthSharp.capacity_iff
#print axioms HHW.Budget.WidthSharp.short_iff
#print axioms HHW.Budget.WidthSharp.at_private_iff
#print axioms HHW.Budget.WidthSharp.short_sharp
#print axioms HHW.ExactPairs.third_line
#print axioms HHW.ExactPairs.first_transition
#print axioms HHW.ExactPairs.up_to_17
#print axioms HHW.ExactPairs.through_three
#print axioms HHW.ExactPairs.through_71
#print axioms HHW.Budget.eight
#print axioms HHW.Budget.through_eight
#print axioms HHW.Budget.least_budget_even
#print axioms HHW.Budget.least_budget_diagonal
#print axioms HHW.Budget.nine_cutoff
#print axioms HHW.Budget.least_budget26
#print axioms HHW.Budget.WidthSharp.gap_iff
#print axioms HHW.Budget.WidthSparse.joint_bound
#print axioms HHW.Budget.WidthSparse.plus_four
#print axioms HHW.Budget.WidthSparse.upper
#print axioms HHW.Budget.WidthSparse.exact_seven
#print axioms HHW.Budget.WidthSparse.joint_seven
#print axioms HHW.Budget.WidthSparse.joint_iff
#print axioms HHW.Budget.total_even_iff
#print axioms HHW.Budget.positive_even_of_check
#print axioms HHW.Budget.wide_even_of_check
#print axioms HHW.Budget.four_even_of_checks
#print axioms HHW.Budget.Square.point_iff
#print axioms HHW.Budget.Square.boundary
#print axioms HHW.Budget.Square.bracket
#print axioms HHW.Budget.Square.point_rounded
#print axioms HHW.Budget.Square.first_indices
#print axioms HHW.Star.Trace.pinned_large
#print axioms HHW.Star.shifted_cross
#print axioms HHW.Star.shifted_fourth
#print axioms HHW.Budget.WidthSharp.Greedy.exact_iff
#print axioms HHW.Budget.WidthSharp.Greedy.gap_iff
#print axioms HHW.Budget.WidthSharp.Greedy.after_gap
#print axioms HHW.Budget.WidthSharp.Greedy.one_large_iff
#print axioms HHW.Budget.Equal.Three.three_tree_iff
#print axioms HHW.Budget.Equal.Three.three_iff
#print axioms HHW.Budget.WidthSharp.Greedy.uniform_iff
#print axioms HHW.Budget.WidthSharp.Greedy.binomial_gap
#print axioms HHW.Budget.WidthSharp.Greedy.one_positive_iff
#print axioms HHW.Budget.Joint.single_two_sums
#print axioms HHW.Budget.Joint.single_quadratic
#print axioms HHW.Budget.Solvable.single_total
#print axioms HHW.Budget.compact29
#print axioms HHW.Budget.compact30
#print axioms HHW.Budget.compact_even
#print axioms HHW.Budget.compact_diagonal
#print axioms HHW.Budget.Square.global
#print axioms HHW.Budget.Square.tally
#print axioms HHW.Budget.Square.strict_local
#print axioms HHW.Budget.Square.shifted_prefix
#print axioms HHW.Budget.Square.shifted_dense
#print axioms HHW.ExactPairs.strong_line
#print axioms HHW.ExactPairs.plus_two_line
#print axioms HHW.ExactPairs.six_gap
#print axioms HHW.ExactPairs.up_to_23
#print axioms HHW.ExactPairs.through_thrice
#print axioms HHW.ExactPairs.through_96
#print axioms HHW.Budget.FirstNegative.Timing.timed_upper
#print axioms HHW.Budget.FirstNegative.Timing.price_upper
#print axioms HHW.Budget.FirstNegative.Timing.price_exact
#print axioms HHW.Budget.FirstNegative.Timing.price_all
#print axioms HHW.Budget.FirstNegative.Timing.height_exact
#print axioms HHW.Budget.Joint.eight29
#print axioms HHW.Budget.WidthSparse.nine_upper
#print axioms HHW.Budget.WidthSparse.nine_iff
#print axioms HHW.eight_flat
#print axioms HHW.eight_odd_saving
#print axioms HHW.Star.Trace.descend
#print axioms HHW.Star.strict_iff_reduce
#print axioms HHW.Star.Trace.by_widths
#print axioms HHW.Odd30.offset_five
#print axioms HHW.Odd30.notSolvable_30_8_24
#print axioms HHW.Budget.Square.strict_triangle
#print axioms HHW.Budget.Square.triangular_prefix
#print axioms HHW.Budget.Square.triangle_finite
#print axioms HHW.ExactPairs.unbounded_gap
#print axioms HHW.ExactPairs.joint_gap
#print axioms HHW.Budget.PairTail.exceptions
#print axioms HHW.Budget.PairTail.triple_tail
#print axioms HHW.Budget.PairTail.four_of_row
#print axioms HHW.Budget.PairTail.iff_of_row
#print axioms HHW.Budget.PairTail.five_early
#print axioms HHW.Budget.WidthSparse.first_saving
#print axioms HHW.Budget.WidthSparse.optimal_charge
#print axioms HHW.Budget.WidthSparse.forced_prefix
#print axioms HHW.Budget.WidthSparse.eleven_of_checks
#print axioms HHW.Window.recover
#print axioms HHW.Window.four
#print axioms HHW.Window.cofinal
#print axioms HHW.Window.sparse_iff
#print axioms HHW.Odd9.exact_30_9
#print axioms HHW.Window.thirty
#print axioms HHW.Window.shared_failure
#print axioms HHW.Window.length_iff
#print axioms HHW.ExactPairs.graph_exact_iff
#print axioms HHW.ExactPairs.graph_one_extra
#print axioms HHW.ExactPairs.two_slope_bound
#print axioms HHW.ExactPairs.linear_gap
#print axioms HHW.ExactPairs.linear_gap_32
#print axioms HHW.Budget.PairTail.uniform
#print axioms HHW.Budget.PairTail.six_iff
#print axioms HHW.Budget.PairTail.four_suffices
#print axioms HHW.Budget.PairTail.five_iff
#print axioms HHW.Budget.WidthShift.all_four
#print axioms HHW.Budget.WidthShift.all_five
#print axioms HHW.Budget.WidthShift.plus_five
#print axioms HHW.Budget.Equal.PlusFive.implies_boundary
#print axioms HHW.Budget.Equal.PlusFive.exact_iff
#print axioms HHW.Budget.Equal.PlusFive.through_eight
#print axioms HHW.eight_second
#print axioms HHW.Star.fourth_pair
#print axioms HHW.Star.fourth_triangle_large
#print axioms HHW.Star.PairWidths.schedule
#print axioms HHW.Star.schedule_iff
#print axioms HHW.eight_third
#print axioms HHW.sharp_block
#print axioms HHW.eight_through_35
#print axioms HHW.nine_through_32
#print axioms HHW.B_fifteen
#print axioms HHW.through_fifteen_or_46
#print axioms HHW.dStar_through_46
#print axioms HHW.fifteen_values
#print axioms HHW.next_cases_fifteen
#print axioms HHW.fifteen_positive
#print axioms HHW.budget_through_fourteen
#print axioms HHW.Budget.cutoff_fourteen
#print axioms HHW.Budget.no_width_three
#print axioms HHW.Budget.even_width_iff
#print axioms HHW.Budget.first_width_iff
#print axioms HHW.Budget.width_diagonal
#print axioms HHW.Budget.WidthSparse.joint_eight
#print axioms HHW.Budget.WidthSparse.first_eight
#print axioms HHW.Budget.WidthSparse.best_eight
#print axioms HHW.Budget.WidthSparse.ninth
#print axioms HHW.Budget.WidthSparse.ninth_prefix
