import Single.Triple

/-! After any increment by three, the next increment is two if and
    only if one of three specified two-pool states fits its budget. -/
namespace HHW.Single
open Lower

variable {U p₀ A : List Nat} {d h n : Nat}

theorem negative_cost (hu : U.Nodup) (hp : p₀.Nodup) (sp : p₀ ⊆ U)
    (ha : A.Nodup) (sa : A ⊆ U) :
    Solve h (avoid U A) d [p₀] ↔ H (avoid p₀ A).length (U.length-A.length) d ≤ h := by
  have sub : avoid p₀ A ⊆ avoid U A := by
    intro i hi
    obtain ⟨ip,out⟩ := in_avoid.mp hi
    exact in_avoid.mpr ⟨sp ip,out⟩
  rw [← avoid_len hu ha sa,H_labels (avoid_nd hu _) (avoid_nd hp _) sub]
  constructor
  · intro tree
    apply weakenSolve (List.Subset.refl _) _ tree
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact ⟨_,List.mem_cons_self,fun _ m => (in_avoid.mp m).1⟩
  · intro tree
    apply Tree.mono tree
    intro X hx
    refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
    intro q hq
    rw [List.mem_singleton.mp hq]
    obtain ⟨i,ix,ip⟩ := hx.2.2.2 _ List.mem_cons_self
    exact ⟨i,ix,in_avoid.mpr ⟨ip,(in_avoid.mp (hx.2.1 ix)).2⟩⟩

/-- The first triple has tested positive, as has the specified second
    query. The defect count is d+1, one more than the index of B. -/
def Prefix (d : Nat) (A : List Nat) : Prop :=
  Solve (B d) (List.range (B d+5)) (d+1) [A,[0,1,2]]

def Local (d : Nat) : Prop :=
  Prefix d [0,3,4] ∨ Prefix d [3,4,5,6] ∨ (3 ≤ p d ∧ Prefix d [3,4,5])

private theorem in_range (lo : 3 ≤ n) {i : Nat} (hi : i ≤ 6) :
    i ∈ List.range (n+5) := List.mem_range.mpr (by omega)

private theorem neg_cost (hd : 1 ≤ d) (ha : A.Nodup) (sa : ∀ x ∈ A, x ≤ 6) :
    Solve (B d) (avoid (List.range (B d+5)) A) (d+1) [[0,1,2]] ↔
      H (avoid [0,1,2] A).length (B d+5-A.length) (d+1) ≤ B d := by
  have bd := (B_bounds hd).1
  have mem := @in_range (B d) (by omega)
  have small : [0,1,2] ⊆ List.range (B d+5) := by
    intro i hi
    apply mem
    simp at hi
    omega
  simpa only [List.length_range] using
    (negative_cost (h := B d) (d := d+1) List.nodup_range (by decide) small ha
      (fun i hi => mem (sa i hi)))

theorem p_three_iff (hd : 1 ≤ d) :
    H 3 (B d+2) (d+1) ≤ B d ↔ 3 ≤ p d := by
  have := (B_bounds hd).1
  have := H_upper 3 (B d+2) (d+1)
  have := C_iff (by decide : 2 ≤ 3) (by omega : 1 ≤ d+1) (by omega : d+1 < B d+2)
  rw [p_iff hd (by decide)]
  omega

private theorem shrink_neg (hd : 1 ≤ d)
    (neg : Solve (B d) (avoid (List.range (B d+5)) [3,4,5]) (d+1) [[0,1,2]]) :
    3 ≤ p d := by
  rw [neg_cost hd (by decide) (by decide)] at neg
  change H 3 (B d+5-3) (d+1) ≤ B d at neg
  rw [show B d+5-3 = B d+2 by omega] at neg
  exact (p_three_iff hd).mp neg

private theorem sufficient (hd : 1 ≤ d) (localCase : Local d) :
    H 3 (B d+5) (d+1) ≤ B d+1 := by
  rw [H_le]
  have bd := (B_bounds hd).1
  rcases localCase with cross | four | ⟨three,disjoint⟩
  · apply join (q := [0,3,4])
    refine ⟨?_,cross⟩
    change Solve (B d) (avoid (List.range (B d+5)) [0,3,4]) (d+1) [[0,1,2]]
    rw [neg_cost hd (by decide) (by decide)]
    change H 2 (B d+5-3) (d+1) ≤ B d
    rw [show B d+5-3 = B d+1+1 by omega,H_two (by omega),Profile.next1 hd]
    omega
  · apply join (q := [3,4,5,6])
    refine ⟨?_,four⟩
    change Solve (B d) (avoid (List.range (B d+5)) [3,4,5,6]) (d+1) [[0,1,2]]
    rw [neg_cost hd (by decide) (by decide)]
    exact Nat.le_trans (H_upper _ _ _) (by simp)
  · apply join (q := [3,4,5])
    refine ⟨?_,disjoint⟩
    change Solve (B d) (avoid (List.range (B d+5)) [3,4,5]) (d+1) [[0,1,2]]
    rw [neg_cost hd (by decide) (by decide)]
    change H 3 (B d+5-3) (d+1) ≤ B d
    rw [show B d+5-3 = B d+2 by omega]
    exact (p_three_iff hd).mpr three

private theorem necessary (hd : 1 ≤ d) (large : B (d+1) = B d+3)
    (cheap : H 3 (B d+5) (d+1) ≤ B d+1) : Local d := by
  have bd := (B_bounds hd).1
  have high := (Profile.jump hd).2.mp large
  have sol : Solve (B d+1) (List.range (B d+5)) (d+1) [[0,1,2]] := H_le.mp cheap
  obtain ⟨r,sr,t⟩ := first_split sol
  obtain ⟨a,sub,can,split⟩ := canonical_split List.nodup_range sr t
  have mem := @in_range (B d) (by omega)
  have old (x y : Nat) (xy : x < y) (small : y ≤ 2) (hit : y ∈ a) : x ∈ a := by
    apply can x (mem (by omega)) y (mem (by omega)) xy _ hit
    intro u hu
    rw [List.mem_singleton.mp hu]
    simp
    omega
  have out (x y : Nat) (xy : x < y) (big : 3 ≤ x) (hit : y ∈ a) : x ∈ a := by
    apply can x (List.mem_range.mpr (Nat.lt_trans xy (List.mem_range.mp (sub hit))))
      y (sub hit) xy _ hit
    intro u hu
    rw [List.mem_singleton.mp hu]
    simp
    omega
  have cap (x : Nat) (big : 3 ≤ x) (absent : x ∉ a) (y : Nat) (hit : y ∈ a) :
      y < x := by
    by_cases eq : x = y
    · exact False.elim (absent (eq ▸ hit))
    · exact Nat.lt_of_not_ge (fun le => absent (out x y (by omega) big hit))
  have one : 1 ∉ a := by
    intro has
    have zero := old 0 1 (by decide) (by decide) has
    have yes : Solve (B d) (List.range (B d+5)) (d+1) [[0,1]] := by
      apply weakenSolve (List.Subset.refl _) _ split.2
      intro u hu
      refine ⟨[0,1],List.mem_cons_self,?_⟩
      rcases List.mem_cons.mp hu with rfl | rem
      · simp [List.cons_subset,zero,has]
      · rw [List.mem_singleton.mp rem]
        decide
    have pair : H 2 (B d+5) (d+1) ≤ B d := H_le.mpr yes
    rw [show B d+5 = B d+4+1 by omega,H_two (by omega)] at pair
    have := M_sub d (by omega : B d+2 ≤ B d+4)
    omega
  have two : 2 ∉ a := fun hit => one (old 1 2 (by decide) (by decide) hit)
  have smallImpossible : ¬ H 2 (B d+3) (d+1) ≤ B d := by
    rw [show B d+3 = B d+2+1 by omega,H_two (by omega)]
    omega
  by_cases has0 : 0 ∈ a
  · have has4 : 4 ∈ a := by
      apply Classical.byContradiction
      intro no
      have tiny : a ⊆ [0,3] := by
        intro i hi
        have top := cap 4 (by decide) no i hi
        have i1 : i ≠ 1 := fun e => one (e ▸ hi)
        have i2 : i ≠ 2 := fun e => two (e ▸ hi)
        simp
        omega
      have neg := split.neg tiny
      rw [neg_cost hd (by decide) (by decide)] at neg
      change H 2 (B d+5-2) (d+1) ≤ B d at neg
      rw [show B d+5-2 = B d+3 by omega] at neg
      exact smallImpossible neg
    have has3 := out 3 4 (by decide) (by decide) has4
    exact .inl (split.pos (by simp [List.cons_subset,has0,has3,has4]))
  · have bottom (i : Nat) (hi : i ∈ a) : 3 ≤ i := by
      have i0 : i ≠ 0 := fun e => has0 (e ▸ hi)
      have i1 : i ≠ 1 := fun e => one (e ▸ hi)
      have i2 : i ≠ 2 := fun e => two (e ▸ hi)
      omega
    have has5 : 5 ∈ a := by
      apply Classical.byContradiction
      intro no
      have tiny : a ⊆ [3,4] := by
        intro i hi
        have := cap 5 (by decide) no i hi
        have := bottom i hi
        simp
        omega
      have neg := split.neg tiny
      rw [neg_cost hd (by decide) (by decide)] at neg
      change H 3 (B d+5-2) (d+1) ≤ B d at neg
      rw [show B d+5-2 = B d+3 by omega] at neg
      exact smallImpossible (Nat.le_trans (H_s_mono _ _ (by decide : 2 ≤ 3)) neg)
    have has3 := out 3 5 (by decide) (by decide) has5
    have has4 := out 4 5 (by decide) (by decide) has5
    by_cases has6 : 6 ∈ a
    · exact .inr (.inl (split.pos (by simp [List.cons_subset,has3,has4,has5,has6])))
    · have tiny : a ⊆ [3,4,5] := by
        intro i hi
        have := cap 6 (by decide) has6 i hi
        have := bottom i hi
        simp
        omega
      exact .inr (.inr ⟨shrink_neg hd (split.neg tiny),
        split.pos (by simp [List.cons_subset,has3,has4,has5])⟩)

/-- All increments of three, without an assumption on the previous
    history of the boundary. -/
theorem local_iff (hd : 1 ≤ d) (large : B (d+1) = B d+3) :
    B (d+2) = B d+5 ↔ Local d := by
  have next : 1 ≤ d+1 := by omega
  have eq := (q_infinite next).symm.trans (q_infinite_iff_three next)
  rw [large,show B d+3+2 = B d+5 by omega, show B d+3-2 = B d+1 by omega] at eq
  exact eq.trans ⟨necessary hd large,sufficient hd⟩

#print axioms local_iff

end HHW.Single
