import Budget.EightBase
import Lower.KernelChecker

namespace HHW.Budget.Eight
open Lower (Valid Touch avoid Claim Witness expand expandOne)
open Lower.Kernel
variable {a b c d h : Nat} {U q lo hi : List Nat} {R : List (List Nat)}

def Hard (b : Nat) (s : Claim) := ¬ Solve b s.h (List.range s.n) s.d s.pools

/-- The known defective singleton can be fixed throughout a strategy. -/
theorem single_compress (ha : a ∉ U)
    (s : Solve c h (a :: U) (d+1) ([a] :: R)) : Solve c h U d R := by
  refine Contract.simulate_a (a := a) s ?_
  intro X hx
  exact Lower.Pair.cons_valid hx (fun m => ha (hx.2.1 m)) (fun _ m => .tail _ m)
    (.head _) (.head _)

/-- Contract an isolated positive pair using one fewer test. The surviving
    label b represents the case in which both real items are defective. -/
theorem pair_compress (hab : a ≠ b) (ha : a ∉ U) (hb : ∀ q ∈ R, b ∉ q)
    (s : Solve c (h+1) (a :: b :: U) (d+1) ([a,b] :: R)) :
    Solve c h (b :: U) d R := by
  have fresh : ∀ X, Valid (b :: U) d R X → a ∉ X := by
    intro X hx m
    exact (List.mem_cons.mp (hx.2.1 m)).elim hab ha
  have left : ∀ X, Valid (b :: U) d R X →
      Valid (a :: b :: U) (d+1) ([a,b] :: R) (a :: X) :=
    fun X hx => Lower.Pair.cons_valid hx (fresh X hx) (fun _ m => .tail _ m)
      (.head _) (.head _)
  refine Contract.compress hab s (fun X hx => hx.1) fresh (Lower.Pair.valid_closed hb) left ?_
  intro X hx
  by_cases bx : b ∈ X
  · simpa [Lower.Pair.turn, bx] using left X hx
  · simp only [Lower.Pair.turn, if_neg bx]
    exact Lower.Pair.cons_valid hx bx (fun _ m => .tail _ m)
      (.tail _ (.head _)) (.tail _ (.head _))

theorem expandOne_sound {s t : Claim} {k : Nat}
    (hs : Hard c s) (eq : expandOne s k = some t) : Hard c t := by
  have fresh : s.n ∉ List.range s.n := by simp
  have inc : List.range s.n ⊆ List.range (s.n+1) := fun _ hm =>
    List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hm))
  have top : s.n ∈ List.range (s.n+1) := by simp
  cases k with
  | zero =>
    simp only [expandOne, Option.some.injEq] at eq
    subst t
    intro sol
    exact hs (single_compress fresh
      (weakenSolve (List.cons_subset.mpr ⟨top, inc⟩)
        (fun p hp => ⟨p, hp, List.Subset.refl p⟩) sol))
  | succ b =>
    rw [expandOne] at eq
    split at eq
    · rename_i guard
      obtain ⟨lt, disj⟩ := guard
      cases eq
      intro sol
      have both : s.n :: b :: List.range s.n ⊆ List.range (s.n+1) :=
        List.cons_subset.mpr ⟨top, List.cons_subset.mpr ⟨inc (List.mem_range.mpr lt), inc⟩⟩
      have compressed := pair_compress (Nat.ne_of_gt lt) fresh disj
        (weakenSolve both (fun p hp => ⟨p, hp, List.Subset.refl p⟩) sol)
      exact hs (weakenSolve (List.subset_cons_of_subset b (List.Subset.refl _))
        (fun p hp => ⟨p, hp, List.Subset.refl p⟩) compressed)
    · contradiction

theorem expand_sound {s t : Claim} {ks : List Nat}
    (hs : Hard c s) (eq : expand s ks = some t) : Hard c t := by
  induction ks generalizing s with
  | nil => simp only [expand, Option.some.injEq] at eq; exact eq ▸ hs
  | cons k ks ih =>
    obtain ⟨u, hu, eq'⟩ := Option.bind_eq_some_iff.mp eq
    exact ih (expandOne_sound hs hu) eq'


structure Row where
  budget : Nat
  state : Claim

def Proven (xs : List Row) := ∀ s ∈ xs, Hard s.budget s.state

/-- If charged is true, only a query with at least three in-range
    labels may invoke this witness. -/
structure Rule where
  charged : Bool
  witness : Witness

def Rule.check (r : Rule) (past : List Row) (b h : Nat) (U : List Nat) (d : Nat)
    (R : List (List Nat)) : Bool :=
  checkWitness r.witness (past.map Row.state) h U d R &&
    match past[r.witness.back]? with
    | none => false
    | some s => decide (b - (if r.charged then 1 else 0) ≤ s.budget)

def Rule.blocks (r : Rule) (lo hi : Nat) : Bool :=
  (!r.charged || decide (2 < lo % 63)) && Lower.Kernel.blocks r.witness lo hi

private theorem distinct_sublist (X : List Nat) :
    ∃ Y : List Nat, Y.Sublist X ∧ X ⊆ Y ∧ Y.Nodup := by
  induction X with
  | nil => exact ⟨[], .slnil, List.Subset.refl _, .nil⟩
  | cons a X ih =>
    obtain ⟨Y, hsub, hxy, hn⟩ := ih
    by_cases h : a ∈ Y
    · exact ⟨Y, .cons a hsub, List.cons_subset.mpr ⟨h, hxy⟩, hn⟩
    · exact ⟨a :: Y, .cons_cons a hsub, List.cons_subset_cons _ hxy, List.nodup_cons.mpr ⟨h, hn⟩⟩


theorem length_bound (size : U.length ≤ 27) (sub : q ⊆ U) (l : lo ⊆ q) :
    pack lo % 63 ≤ q.length := by
  obtain ⟨Y, yl, ly, nd⟩ := distinct_sublist lo
  have eq : pack lo = pack Y :=
    calc pack lo = pack lo &&& pack Y := (pack_subset.mpr ly).symm
         _ = pack Y &&& pack lo := Nat.and_comm _ _
         _ = pack Y := pack_subset.mpr yl.subset
  have inc := yl.subset.trans l
  rw [eq, pack_mod nd (Nat.le_trans (nd.length_le_of_subset (inc.trans sub)) size)]
  exact nd.length_le_of_subset inc

theorem restrict_witness {w : Witness} {past : List Row} (hp : Proven past)
    (ok : w.check (past.map Row.state) h U d R = true)
    (budget : (match past[w.back]? with
      | none => false
      | some s => decide (c ≤ s.budget)) = true)
    (branch : Solve c h (w.subproblem U R).1 d (w.subproblem U R).2) : False := by
  cases eq : past[w.back]? with
  | none => simp [eq] at budget
  | some base =>
    simp only [eq, decide_eq_true_eq] at budget
    unfold Witness.check at ok
    rw [List.getElem?_map, eq] at ok
    change (match expand base.state w.cuts with
      | none => false
      | some t =>
        decide (t.h = h ∧ t.d = d) &&
        Lower.renameOK w.mapItem (w.subproblem U R).1 (w.subproblem U R).2
          (List.range t.n) t.pools) = true at ok
    split at ok
    · contradiction
    · rename_i t et
      have hard := expand_sound (hp base (List.mem_of_getElem? eq)) et
      obtain ⟨hd, check⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨rfl, rfl⟩ := of_decide_eq_true hd
      exact hard (renameOK_sound check (Tree.weaken branch budget))

theorem Rule.sound {r : Rule} {past : List Row} (hp : Proven past)
    (ok : r.check past b h U d R = true)
    (blocked : r.blocks (pack lo) (pack hi) = true)
    (size : U.length ≤ 27) (sub : q ⊆ U) (l : lo ⊆ q) (u : q ⊆ hi)
    (cost : c ≤ b) (small : q.length ≤ 2 ∨ c < b) (t : Fork c h U d R q) : False := by
  obtain ⟨cw, budget⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨width, hit⟩ := Bool.and_eq_true_iff.mp blocked
  have limit : c ≤ b - (if r.charged then 1 else 0) := by
    cases hc : r.charged
    · simpa using cost
    · have bound := length_bound size sub l
      simp [hc] at width
      simp only [if_true]
      omega
  apply restrict_witness hp (checkWitness_sound cw) budget
  apply Tree.weaken _ limit
  have tag := blocks_sound hit
  unfold Witness.subproblem
  unfold Witness.excludes at tag
  split at tag
  · rename_i pos
    rw [if_pos pos]
    exact t.pos ((of_decide_eq_true tag).trans l)
  · rename_i neg
    rw [if_neg neg]
    exact t.neg (u.trans (of_decide_eq_true tag))

end HHW.Budget.Eight
