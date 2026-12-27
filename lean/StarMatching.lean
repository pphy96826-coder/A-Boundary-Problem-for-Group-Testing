import StarDescent

/-!
# Scheduling retained pools using positive pairs on negative branches

At a first negative at position j, earlier positives can imply a matching
of positive pairs. Resolving each pair saves a unit in the affine upper
bound. The resulting schedule extends the individual-test width criterion.
-/

namespace HHW.Star

open Lower Single

variable {h b d k : Nat} {U W : List Nat} {S R F : List (List Nat)}

/-- A list of k mutually disjoint pairs of labels of U. -/
inductive Matching : List Nat → Nat → List (List Nat) → Prop where
  | nil (U : List Nat) : Matching U 0 []
  | cons {U : List Nat} {k a b : Nat} {R : List (List Nat)}
      (aU : a ∈ U) (bU : b ∈ U) (ne : a ≠ b)
      (freshA : ∀ p ∈ R, a ∉ p) (freshB : ∀ p ∈ R, b ∉ p)
      (tail : Matching (U.erase a) k R) : Matching U (k+1) ([a,b] :: R)

/-- Ask one member of each pair. Either outcome determines a defective,
and all remaining positive pairs are preserved. -/
theorem Matching.solve (pairs : Matching U k R) (nd : U.Nodup) (fit : k ≤ d) :
    Solve (k + M (U.length-k) (d-k)) U d R := by
  induction pairs generalizing d with
  | nil U =>
    simp only [Nat.zero_add,Nat.sub_zero]
    exact (M_labels nd).mp (Nat.le_refl _)
  | @cons U k a b R au _ _ oa ob _ ih =>
    have rest := ih (d := d-1) (nd.erase a) (by omega)
    rw [List.length_erase_of_mem au,Nat.sub_sub,Nat.sub_sub,Nat.add_comm 1 k] at rest
    have tree := use_pair nd oa ob rest
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at tree
    rw [show k+1+M (U.length-(k+1)) (d-(k+1)) =
      k+M (U.length-(k+1)) (d-(k+1))+1 by omega]
    exact tree

/-- A known positive pool restricted to U may be contained in a pair.
In that case the pair must be positive as well. -/
def ForcesPairs (U : List Nat) (S : List (List Nat)) (k : Nat) : Prop :=
  ∃ R, Matching U k R ∧ ∀ p ∈ R, ∃ s ∈ S, ∀ x ∈ s, x ∈ U → x ∈ p

theorem ForcesPairs.solve (forced : ForcesPairs U S k) (nd : U.Nodup)
    (fit : k ≤ d) : Solve (k + M (U.length-k) (d-k)) U d S := by
  obtain ⟨R,pairs,cover⟩ := forced
  apply (pairs.solve nd fit).mono
  intro X hx
  refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
  intro p hp
  obtain ⟨s,hs,sp⟩ := cover p hp
  obtain ⟨x,ix,ip⟩ := hx.2.2.2 s hs
  exact ⟨x,ix,sp x ip (hx.2.1 ix)⟩

/-- After j tests the target budget is 3d-2-j. The affine upper bound
fits as soon as |U| + 2j ≤ 3d + 2k and there are enough good items. -/
theorem ForcesPairs.affine {j : Nat} (forced : ForcesPairs U S k) (nd : U.Nodup)
    (fit : k ≤ d) (goods : 17 ≤ U.length-d)
    (space : U.length + 2*j ≤ 3*d + 2*k) : Solve (3*d-2-j) U d S := by
  have bound := general_bound (n := U.length-k) (d := d-k) (by omega)
  exact pad (forced.solve nd fit) (by omega)

/-- A schedule is equivalent to a separate solution at each possible
first negative. The list of positive conditions is kept in input order. -/
theorem schedule_iff :
    Schedule W d b S R ↔ R.length ≤ b ∧ ∀ (i : Nat) (hi : i < R.length),
      Solve (b-(i+1)) (avoid W R[i]) d (R.take i ++ S) := by
  induction R generalizing b S with
  | nil => simp [Schedule.nil]
  | cons p R ih =>
    cases b with
    | zero =>
      constructor
      · intro plan
        have := plan.fits
        simp at this
      · simp
    | succ b =>
      constructor
      · intro plan
        refine ⟨plan.fits,?_⟩
        cases plan with
        | step neg rest =>
          intro i hi
          cases i with
          | zero => simpa using neg
          | succ i =>
            have sol := (ih.mp rest).2 i (Nat.lt_of_succ_lt_succ hi)
            rw [List.getElem_cons_succ,List.take_succ_cons,Nat.succ_sub_succ_eq_sub]
            apply weakenSolve (List.Subset.refl _) _ sol
            intro s hs
            exact ⟨s,by simpa [or_left_comm] using hs,List.Subset.refl _⟩
      · rintro ⟨fits,all⟩
        have first := all 0 (by simp)
        rw [List.getElem_cons_zero] at first
        refine Schedule.step (by simpa using first) (ih.mpr ⟨?_,?_⟩)
        · exact Nat.le_of_succ_le_succ fits
        intro i hi
        have sol := all (i+1) (Nat.succ_lt_succ hi)
        rw [List.getElem_cons_succ,List.take_succ_cons,Nat.succ_sub_succ_eq_sub] at sol
        apply weakenSolve (List.Subset.refl _) _ sol
        intro s hs
        exact ⟨s,by simpa [or_left_comm] using hs,List.Subset.refl _⟩

/-- The cheap alternative uses individual tests. The other alternative
uses a matching certified by the earlier positives on this branch. -/
def PairWidths (W : List Nat) (d : Nat) (R : List (List Nat)) : Prop :=
  R.length ≤ 3*d-2 ∧ ∀ (i : Nat) (hi : i < R.length),
    let U := avoid W R[i]
    U.length + i ≤ 3*d-2 ∨ ∃ k, k ≤ d ∧ ForcesPairs U (R.take i) k ∧
      17 ≤ U.length-d ∧ U.length + 2*(i+1) ≤ 3*d + 2*k

theorem PairWidths.schedule (nd : W.Nodup) (cert : PairWidths W d R) :
    Schedule W d (3*d-2) [] R := by
  refine schedule_iff.mpr ⟨cert.1,?_⟩
  intro i hi
  rw [List.append_nil]
  have nu := avoid_nd nd R[i]
  rcases cert.2 i hi with cheap | ⟨k,fit,pairs,good,space⟩
  · have cost : M (avoid W R[i]).length d ≤ 3*d-2-(i+1) :=
      Nat.le_trans (M_le_iff.mpr (individual _ _)) (by omega)
    exact weakenSolve (List.Subset.refl _) (by simp) ((M_labels nu).mp cost)
  · exact pairs.affine nu fit good space

/-- A run of retained triples admits a schedule whenever each negative
leaves one disjoint positive pair per previous test. -/
theorem triple_schedule (nd : W.Nodup) (size : W.length = 3*d+1)
    (hd : 10 ≤ d) (length : R.length ≤ d+1)
    (triple : ∀ p ∈ R, p.Nodup ∧ p ⊆ W ∧ p.length = 3)
    (induced : ∀ (i : Nat) (hi : i < R.length), ForcesPairs (avoid W R[i]) (R.take i) i) :
    Schedule W d (3*d-2) [] R := by
  apply PairWidths.schedule nd
  refine ⟨by omega,?_⟩
  intro i hi
  obtain ⟨np,sp,lp⟩ := triple _ (List.getElem_mem hi)
  have reduced := avoid_len nd np sp
  exact .inr ⟨i,by omega,induced i hi,by omega,by omega⟩

/-- Two crossing triples are schedulable without assuming any values
of the boundary function. Any further tests can use ordinary widths. -/
theorem crossed {P Q : List Nat}
    (nd : W.Nodup) (size : W.length = 3*d+1) (hd : 10 ≤ d)
    (np : P.Nodup) (sp : P ⊆ W) (lp : P.length = 3)
    (nq : Q.Nodup) (sq : Q ⊆ W) (lq : Q.length = 3)
    (cross : (avoid P Q).length = 2)
    (tail : Widths W (3*d-4) R) :
    Schedule W d (3*d-2) [] (P :: Q :: R) := by
  rw [show 3*d-2 = 3*d-4+1+1 by omega]
  refine Schedule.step ?_ (Schedule.step ?_ (tail.schedule nd))
  · have len := avoid_len nd np sp
    exact (M_labels (avoid_nd nd P)).mp
      (Nat.le_trans (M_le_iff.mpr (individual _ _)) (by omega))
  · rw [negative_cost nd np sp nq sq,cross,size,lq]
    have saving := save_on_third (d-1) (by omega)
    have twice := H_two (by omega : d-1 < 3*(d-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d),
      show 3*(d-1)+1 = 3*d+1-3 by omega] at twice
    omega

#print axioms triple_schedule
#print axioms crossed

#print axioms Matching.solve
#print axioms ForcesPairs.solve
#print axioms ForcesPairs.affine
#print axioms schedule_iff
#print axioms PairWidths.schedule

end HHW.Star
