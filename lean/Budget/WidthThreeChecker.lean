import Budget.WidthThreeWitness
import Budget.EightChecker
import Budget.WidthThreeUseful
import Boundary.Speed

namespace HHW.Budget.WidthThree.Engine
open Lower (Valid Claim Witness Canon count avoid)
open Lower.Kernel Boundary.Speed
set_option Elab.async false
set_option maxHeartbeats 6000000

open Eight (Rule Row length_bound inspect leftFail rightFail inspect_sound)
variable {W : Nat}

def branches (W left right : Nat) (past : List Row) (ws : List Rule)
    (b h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat))
    (no : Nat → Nat) (total : Nat) : Bool :=
  decide (1 < total) &&
  ws.all (fun r => r.check past b h U d R) &&
  Lower.Kernel.cover U R (fun lo hi =>
    decide (W < lo % 63) || inspect left right ws b no total (2 ^ h) lo hi)

theorem branches_sound {left right : Nat} {past : List Row} {ws : List Rule}
    {b h d : Nat} {U : List Nat} {R : List (List Nat)} {no : Nat → Nat}
    (hp : Proven W past) (hu : U.Nodup) (hn : U.length ≤ 27)
    (fn : ∀ q, no (pack q) = count (avoid U q) d R)
    (ok : branches W left right past ws b h U d R no (count U d R) = true) :
    ¬ Solve W b (h+1) U d R := by
  intro t
  obtain ⟨items, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨multi, checked⟩ := Bool.and_eq_true_iff.mp items
  obtain ⟨c, q, width, cost, small, sub, canon, tr⟩ := useful hu (of_decide_eq_true multi) t
  obtain ⟨lo, hi, hl, hh, yes⟩ := Lower.Kernel.cover_sound covered sub canon
  have allowed : pack lo % 63 ≤ W := Nat.le_trans (length_bound hn sub hl) width
  have blocked := inspect_sound ((Bool.or_eq_true_iff.mp yes).resolve_left
    (fun bad => Nat.not_lt_of_ge allowed (of_decide_eq_true bad)))
  simp only [leftFail, rightFail, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, fn] at blocked
  rcases blocked with limit | known | (allHit | manyHit) | (allMiss | manyMiss)
  · have := length_bound hn sub hl
    omega
  · obtain ⟨r, hr, hit⟩ := List.any_eq_true.mp known
    exact rule_sound hp (List.all_eq_true.mp checked r hr) hit hn sub hl hh cost small tr.fork
  · have := tr.lo_pos hl
    omega
  · have le := Lower.count_le hu (Tree.forget (CappedTree.forget (tr.fork.pos hl)))
    rw [Lower.count_split U d R lo] at manyHit
    exact Nat.not_le_of_lt manyHit (Nat.add_le_add_left le _)
  · exact (Nat.ne_of_lt (tr.hi_lt hh)) allMiss
  · exact Nat.not_le_of_lt manyMiss
      (Lower.count_le (List.Pairwise.filter _ hu) (Tree.forget (CappedTree.forget (tr.fork.neg hh))))

def check (W left right : Nat) (past : List Row) (ws : List Rule) (s : Row)
    (no : Nat → Nat) (total : Nat) : Bool :=
  decide (2 ^ s.state.h < total) ||
  match s.state.h with
  | 0 => false
  | h+1 => branches W left right past ws s.budget h (List.range s.state.n)
      s.state.d s.state.pools no total

theorem check_sound {left right : Nat} {past : List Row} {ws : List Rule}
    {s : Row} {no : Nat → Nat} {total : Nat}
    (hp : Proven W past) (hn : s.state.n ≤ 27)
    (fn : ∀ q, no (pack q) = count (avoid (List.range s.state.n) q) s.state.d s.state.pools)
    (z : total = count (List.range s.state.n) s.state.d s.state.pools)
    (ok : check W left right past ws s no total = true) : Hard W s.budget s.state := by
  unfold check at ok
  rw [z] at ok
  rcases Bool.or_eq_true_iff.mp ok with cap | val
  · exact fun t => Nat.not_le_of_lt (of_decide_eq_true cap)
      (Lower.count_le List.nodup_range (Tree.forget (CappedTree.forget t)))
  · unfold Hard
    cases hh : s.state.h with
    | zero => simp [hh] at val
    | succ h =>
      rw [hh] at val
      exact branches_sound hp List.nodup_range (by simpa) fn val

def basic (W left right : Nat) (past : List Row) (ws : List Rule) (s : Row) : Bool :=
  let u := pack (List.range s.state.n)
  let t := table s.state.d
  let p := s.state.pools.map pack
  decide (s.state.n ≤ 27 ∧ s.state.d ≤ 10) &&
  check W left right past ws s (fun q => fastTally t (diff u q) p) (fastTally t u p)

theorem basic_sound {left right : Nat} {past : List Row} {ws : List Rule}
    {s : Row} (hp : Proven W past) (ok : basic W left right past ws s = true) :
    Hard W s.budget s.state := by
  unfold basic at ok
  obtain ⟨small, val⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  have len : (List.range s.state.n).length ≤ 27 := by simpa
  apply check_sound hp hn _ _ val
  · intro q
    exact (fastTally_eq ..).trans (tally_avoid _ List.nodup_range len hd q)
  · exact (fastTally_eq ..).trans (tally_eq _ List.nodup_range len hd)

end HHW.Budget.WidthThree.Engine
