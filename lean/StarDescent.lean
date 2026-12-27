import StarThird

/-!
# Prepending positive pools and descending to a smaller obstruction

The main lemma permits arbitrary continuation trees after the first
negative answer. A sufficient cardinality test uses only individual tests.
Combining this with retained block constraints yields a descent rule for
a hypothetical short tree, valid with any number of positive pools.
-/

namespace HHW.Star

open Lower Single

variable {n h b q t d e k : Nat} {U W V A D : List Nat}
  {S R F : List (List Nat)} {u : ORTree n} {c : Nat → Nat}

/-- Ask the tests of R in order. S lists the positives already known.
Only the first negative answer in the sequence needs a continuation. -/
inductive Schedule (W : List Nat) (e : Nat) :
    Nat → List (List Nat) → List (List Nat) → Prop where
  | nil {b : Nat} {S : List (List Nat)} : Schedule W e b S []
  | step {b : Nat} {p : List Nat} {S R : List (List Nat)}
      (neg : Solve b (avoid W p) e S)
      (rest : Schedule W e b (p :: S) R) :
      Schedule W e (b+1) S (p :: R)

theorem Schedule.fits (plan : Schedule W e b S R) : R.length ≤ b := by
  induction plan with
  | nil => exact Nat.zero_le _
  | step _ _ ih => exact Nat.succ_le_succ ih

/-- A solution at the all-positive endpoint gives a solution at the start. -/
theorem Schedule.prepend (plan : Schedule W e b S R)
    (yes : Solve (b-R.length) W e (R ++ S)) : Solve b W e S := by
  induction plan with
  | nil => exact yes
  | @step b p S R neg _ ih =>
    apply join (q := p)
    refine ⟨neg,ih ?_⟩
    rw [List.length_cons,Nat.succ_sub_succ_eq_sub] at yes
    apply weakenSolve (List.Subset.refl _) _ yes
    intro s hs
    refine ⟨s,?_,List.Subset.refl _⟩
    simp only [List.cons_append,List.mem_cons,List.mem_append] at hs ⊢
    rcases hs with rfl | hs
    · exact .inr (.inl rfl)
    · exact hs.imp_right Or.inr

/-- The first negative at zero-based index i leaves b-i-1 tests. Every untested item outside the negative pool can then be read
individually except for the final item. -/
def Widths (W : List Nat) (b : Nat) (R : List (List Nat)) : Prop :=
  R.length ≤ b ∧ ∀ (i : Nat) (hi : i < R.length),
    (avoid W R[i]).length + i ≤ b

theorem Widths.schedule (nw : W.Nodup) (widths : Widths W b R) :
    Schedule W e b S R := by
  induction R generalizing b S with
  | nil => exact .nil
  | cons p R ih =>
    obtain ⟨fits,bounds⟩ := widths
    rw [List.length_cons] at fits
    cases b with
    | zero => omega
    | succ b =>
      apply Schedule.step
      · have first := bounds 0 (by simp)
        simp only [List.getElem_cons_zero,Nat.add_zero] at first
        have cost : M (avoid W p).length e ≤ b :=
          Nat.le_trans (M_le_iff.mpr (individual _ _)) (by omega)
        exact weakenSolve (List.Subset.refl _) (by simp)
          ((M_labels (avoid_nd nw p)).mp cost)
      · apply ih
        refine ⟨by omega,?_⟩
        intro i hi
        have later := bounds (i+1) (Nat.succ_lt_succ hi)
        rw [List.getElem_cons_succ] at later
        omega

/-- With 3e+1 items and budget 3e-2, the test in position i (one-based)
must contain at least i+2 items of W for this sufficient schedule. -/
theorem widths_iff (he : 1 ≤ e) (size : W.length = 3*e+1) :
    Widths W (3*e-2) R ↔
      R.length ≤ 3*e-2 ∧ ∀ (i : Nat) (hi : i < R.length),
        i+3 ≤ (W.filter (fun x => decide (x ∈ R[i]))).length := by
  have count (p : List Nat) :
      (W.filter (fun x => decide (x ∈ p))).length + (avoid W p).length = W.length := by
    have eq := (List.filter_append_perm (fun x => decide (x ∈ p)) W).length_eq
    simpa [avoid] using eq
  constructor
  · rintro ⟨fits,widths⟩
    refine ⟨fits,?_⟩
    intro i hi
    have eq := count R[i]
    have w := widths i hi
    omega
  · rintro ⟨fits,min_size⟩
    refine ⟨fits,?_⟩
    intro i hi
    have eq := count R[i]
    have w := min_size i hi
    omega

/-- More generally, any first-negative continuations that meet the budget
make the same lower bound valid for the retained positive pools. -/
theorem Schedule.lower (plan : Schedule W e b [] R) (nw : W.Nodup)
    (inside : W ⊆ V) (hard : b < M W.length e)
    (sol : Solve k V e R) : b + 1 - R.length ≤ k := by
  apply Nat.le_of_not_gt
  intro short
  have tail : Solve (b-R.length) W e (R ++ []) := by
    rw [List.append_nil]
    exact pad (weakenSolve inside
      (fun p hp => ⟨p,hp,List.Subset.refl _⟩) sol) (by omega)
  exact (Nat.not_le_of_gt hard) ((M_labels nw).mpr (plan.prepend tail))

/-- A forbidden prefix may retain any list of pools for which the
negative continuations have already been scheduled. -/
theorem Trace.scheduled (path : Trace U u F q) (nd : U.Nodup)
    (sub : U ⊆ List.range n) (ok : Correct u d h)
    (arrange : (A ++ (D ++ V)).Perm U) (count : d = e + D.length + A.length)
    (rep : Represents (D ++ V) V c) (cover : CoverExcept A c (V.length-e) R F)
    (plan : Schedule W e b [] R) (nw : W.Nodup) (inside : W ⊆ V)
    (hard : b < M W.length e) : q + D.length + b + 1 ≤ h + R.length := by
  have fits := plan.fits
  have cost := path.residual_cost nd sub ok arrange count rep cover
    (by omega : 0 < b+1-R.length) (fun _ sol => plan.lower nw inside hard sol)
  omega

/-- A purely cardinality-based criterion at the putative first short jump.
No limitation is imposed on how the pools intersect. -/
theorem Trace.by_widths (top : B t = 3*t-1) (path : Trace U u F q)
    (nd : U.Nodup) (sub : U ⊆ List.range n) (ok : Correct u d h)
    (arrange : (A ++ (D ++ V)).Perm U) (count : d = e + D.length + A.length)
    (he : 1 ≤ e) (et : e < t) (rep : Represents (D ++ V) V c)
    (cover : CoverExcept A c (V.length-e) R F) (nw : W.Nodup)
    (inside : W ⊆ V) (size : W.length = 3*e+1)
    (widths : Widths W (3*e-2) R) :
    q + 3*d ≤ h + 2*D.length + 3*A.length + R.length + 1 := by
  have low := earlier_floor top he et (Nat.le_of_eq size.symm)
  have cost := path.scheduled nd sub ok arrange count rep cover
    (widths.schedule nw) nw inside (by omega)
  omega

/-- At the shifted size, a short tree is equivalent to a strict
failure at the very next defective count, even after earlier failures. -/
theorem short_iff (hd : 1 ≤ d) :
    M (3*d+1) d ≤ 3*d-2 ↔ B (d+1) ≤ 3*d+1 := by
  have up := (B_bounds hd).2
  constructor
  · intro short
    by_cases eq : B d = 3*d
    · have := Profile.next1 hd
      rw [eq] at this
      omega
    have le := M_sub d (by omega : B d+2 ≤ 3*d+1)
    have := Profile.next2 hd
    omega
  · intro jump
    have := Profile.upper hd (by omega : B d < 3*d+1)
    omega

/-- A contraction of a prefix, followed by a schedule on the survivors,
produces a short shifted tree. There is no boundary hypothesis. -/
theorem Trace.descend (path : Trace U u F q) (nd : U.Nodup)
    (sub : U ⊆ List.range n) (ok : Correct u d h)
    (arrange : (A ++ (D ++ V)).Perm U) (count : d = e + D.length + A.length)
    (rep : Represents (D ++ V) V c)
    (cover : CoverExcept A c (V.length-e) R F) (nw : W.Nodup)
    (inside : W ⊆ V) (size : W.length = 3*e+1)
    (plan : Schedule W e (3*e-2) [] R)
    (budget : h+2*D.length+3*A.length+R.length+2 ≤ q+3*d) :
    M (3*e+1) e ≤ 3*e-2 := by
  have low := path.residual nd sub ok arrange count rep cover
  have yes : Solve (3*e-2-R.length) W e (R ++ []) := by
    rw [List.append_nil]
    exact pad (weakenSolve inside (fun p hp => ⟨p,hp,List.Subset.refl _⟩) low)
      (by omega)
  rw [← size]
  exact (M_labels nw).mpr (plan.prepend yes)

/-- A purely structural certificate in one root-to-node prefix. The
target count must be positive and strictly smaller. -/
def Reducible (d : Nat) (u : ORTree (3*d+1)) : Prop :=
  ∃ (U A D V W : List Nat) (F R : List (List Nat)) (c : Nat → Nat) (q e : Nat),
    Trace U u F q ∧ U.Nodup ∧ U ⊆ List.range (3*d+1) ∧
    (A ++ (D ++ V)).Perm U ∧ d = e + D.length + A.length ∧
    1 ≤ e ∧ e < d ∧ Represents (D ++ V) V c ∧ CoverExcept A c (V.length-e) R F ∧
    W.Nodup ∧ W ⊆ V ∧ W.length = 3*e+1 ∧
    Schedule W e (3*e-2) [] R ∧ 2*D.length+3*A.length+R.length ≤ q

theorem Reducible.smaller {u : ORTree (3*d+1)} (cert : Reducible d u)
    (ok : Correct u d (3*d-2)) : ∃ e, 1 ≤ e ∧ e < d ∧ M (3*e+1) e ≤ 3*e-2 := by
  obtain ⟨U,A,D,V,W,F,R,c,q,e,path,nd,sub,arrange,count,he,lt,rep,cover,
      nw,inside,size,plan,budget⟩ := cert
  exact ⟨e,he,lt,path.descend nd sub ok arrange count rep cover nw inside
    size plan (by omega)⟩

/-- The universal strict assertion is equivalent to finding one
contraction certificate in each hypothetical short shifted tree.
Only pruned correct trees need to be considered. -/
theorem strict_iff_reduce :
    (∀ s, 1 ≤ s → 3*s-1 ≤ B s) ↔
    (∀ d, 1 ≤ d → ∀ u : ORTree (3*d+1), Correct u d (3*d-2) →
      u.Pruned (fun xs => xs.length = 3*d+1 ∧ xs.count true = d) → Reducible d u) := by
  constructor
  · intro strict d hd u ok _
    have raw := (Trace.nil (U := List.range (3*d+1)) u).continuation (List.Subset.refl _) ok
    have short := (M_labels List.nodup_range).mpr raw
    rw [List.length_range] at short
    have := (short_iff hd).mp short
    have := strict (d+1) (by omega)
    omega
  · intro reduce
    have deny (d : Nat) (hd : 1 ≤ d) : ¬ M (3*d+1) d ≤ 3*d-2 := by
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro short
        obtain ⟨u,height,pruned,correct⟩ := (M_le_iff.mp short).exists_pruned_tree
        have ok : Correct u d (3*d-2) :=
          fun xs len cnt => ⟨correct xs len cnt,Nat.le_trans (Budget.tests_le_height u xs) height⟩
        obtain ⟨e,he,lt,less⟩ := (reduce d hd u ok pruned).smaller ok
        exact ih e lt he less
    rintro (_|d) hd
    · omega
    by_cases low : 1 ≤ d
    · have := mt (short_iff low).mpr (deny d low)
      omega
    rw [show d = 0 by omega,B_one]
    decide

#print axioms short_iff
#print axioms Trace.descend
#print axioms Reducible.smaller
#print axioms strict_iff_reduce

#print axioms Schedule.prepend
#print axioms Widths.schedule
#print axioms widths_iff
#print axioms Schedule.lower
#print axioms Trace.scheduled
#print axioms Trace.by_widths

end HHW.Star
