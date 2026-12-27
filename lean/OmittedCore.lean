import DistinguishedPair
import Single.First

/-!
# A common item of every omitted defective set

For an arbitrary family on the d-layer, a label a is in its omitted
core when every excluded defective d-set contains a. If restricting
the full layer to this family reduces the optimum, the gain is exactly
one test. Deleting a from the first query of an optimal tree leaves
an optimal first query in the ordinary problem on n−1 labels.

Beyond the ordinary boundary the resulting query must have size at
least two. At or below the boundary two core labels imply the exact
location of any gain and exclude singleton openings as well.
-/

namespace HHW.OmittedCore
open Lower DistinguishedPair

variable {U X A : List Nat} {P : List Nat → Prop}
  {a b x h d n : Nat}

/-- Every omitted defective d-set contains a. -/
def Core (U : List Nat) (d : Nat) (P : List Nat → Prop) (a : Nat) : Prop :=
  a ∈ U ∧ ∀ X, Valid U d [] X → a ∉ X → P X

/-- Fix any core label good. All ordinary candidates on the other
    labels occur. -/
theorem lower (nd : U.Nodup) (core : Core U d P a) (t : Tree h P) :
    M (U.length-1) d ≤ h := by
  rw [← List.length_erase_of_mem core.1,Single.M_labels (nd.erase a)]
  apply t.mono
  intro X v
  exact core.2 X ⟨v.1,v.2.1.trans List.erase_subset,v.2.2⟩
    (fun ix => nd.not_mem_erase (v.2.1 ix))

/-- Every gain is exactly one test. -/
theorem gain (nd : U.Nodup) (core : Core U d P a) (size : d+2 ≤ U.length)
    (t : Tree h P) (better : h < M U.length d) :
    M (U.length-1) d = h ∧ M U.length d = h+1 ∧ ∀ k < h, ¬ Tree k P := by
  have low := lower nd core t
  have high := M_le_iff.mpr
    (add_one (by omega : d < U.length-1) (minimax (U.length-1) d).1)
  rw [show U.length-1+1 = U.length by omega] at high
  refine ⟨by omega,by omega,?_⟩
  intro k lt tr
  have := lower nd core tr
  omega

/-- Every first query realizing a gain induces an optimal ordinary
    first query after deletion of each core label. -/
theorem first (nd : U.Nodup) (core : Core U d P a) (size : d+2 ≤ U.length)
    (na : A.Nodup) (sub : A ⊆ U) (t : Opens h P A) (better : h+1 < M U.length d) :
    Single.First (U.length-1) d (A.erase a).length := by
  have opt := (gain nd core size t.tree better).1
  have sub' : A.erase a ⊆ U.erase a := by
    intro i m
    obtain ⟨ne,im⟩ := na.mem_erase_iff.mp m
    exact nd.mem_erase_iff.mpr ⟨ne,sub im⟩
  have split : Split h (U.erase a) d [] (A.erase a) := by
    constructor
    · apply t.1.mono
      intro X v
      have sx : X ⊆ U.erase a :=
        fun _ m => (Single.in_avoid.mp (v.2.1 m)).1
      refine ⟨core.2 X ⟨v.1,sx.trans List.erase_subset,v.2.2⟩
        (fun m => nd.not_mem_erase (sx m)),?_⟩
      rintro ⟨i,ix,ia⟩
      obtain ⟨iu,out⟩ := Single.in_avoid.mp (v.2.1 ix)
      exact out (na.mem_erase_iff.mpr ⟨(nd.mem_erase_iff.mp iu).1,ia⟩)
    · apply t.2.mono
      intro X v
      obtain ⟨i,ix,ia⟩ := v.2.2.2 _ List.mem_cons_self
      exact ⟨core.2 X ⟨v.1,v.2.1.trans List.erase_subset,v.2.2.1,by simp⟩
        (fun m => nd.not_mem_erase (v.2.1 m)),i,ix,List.erase_subset ia⟩
  have costs := (Single.split_cost (nd.erase a) (na.erase a) sub').mp split
  have len := (na.erase a).length_le_of_subset sub'
  rw [List.length_erase_of_mem core.1] at costs len
  exact Single.first_iff.mpr (by omega)

/-- With n>B(d), the ordinary cost cannot rise at both n−1 and n. -/
theorem sparse_step (hd : 1 ≤ d) (outside : B d < n) :
    M n d ≤ M (n-2) d + 1 := by
  have bd := (B_bounds hd).1
  by_cases atFirst : n = B d + 1
  · subst n
    have low := (B_iff hd (by omega : d < B d+1-2)).mpr (by omega)
    have := Profile.next1 hd
    omega
  by_cases atSecond : n = B d + 2
  · subst n
    have low := (B_iff hd (by omega : d < B d+2-2)).mpr (by omega)
    have step := M_le_iff.mpr
      (add_one (by omega : d < B d+1) (minimax (B d+1) d).1)
    rw [show B d+1+1 = B d+2 by omega] at step
    have := Profile.next1 hd
    omega
  have short : M (n-2) d + 1 < n-2 := by
    have le := M_le_iff.mpr (individual (n-2) d)
    have := B_iff hd (by omega : d < n-2)
    omega
  have step := M_le_iff.mpr (add_two (by omega) short (minimax (n-2) d).1)
  rwa [show n-2+2 = n by omega] at step

/-- A gain outside the boundary forces a two-term plateau immediately
    before n and a second one beginning at n. -/
theorem sparse_profile (nd : U.Nodup) (core : Core U d P a)
    (hd : 1 ≤ d) (outside : B d < U.length) (t : Tree h P) (better : h < M U.length d) :
    M (U.length-2) d = h ∧ M (U.length-1) d = h ∧
    M U.length d = h+1 ∧ M (U.length+1) d = h+1 := by
  have bd := (B_bounds hd).1
  obtain ⟨prev,cur,_⟩ := gain nd core (by omega) t better
  have lo := Single.M_sub d (by omega : U.length-2 ≤ U.length-1)
  have step := sparse_step hd outside
  have low := Single.M_sub d (by omega : U.length ≤ U.length+1)
  have high := sparse_step hd (by omega : B d < U.length+1)
  rw [show U.length+1-2 = U.length-1 by omega] at high
  omega

/-- After removal of any one core label at least two active items must
    remain in the first pool. In particular no pair meeting the core
    can open an improving strategy. -/
theorem sparse_open (nd : U.Nodup) (core : Core U d P a)
    (hd : 1 ≤ d) (outside : B d < U.length)
    (na : A.Nodup) (sub : A ⊆ U) (t : Opens h P A) (better : h+1 < M U.length d) :
    2 ≤ (A.erase a).length := by
  have bd := (B_bounds hd).1
  have costs := Single.first_iff.mp (first nd core (by omega) na sub t better)
  have prof := sparse_profile nd core hd outside t.tree better
  apply Nat.le_of_not_gt
  intro small
  have := Single.M_sub d (by omega : U.length-2 ≤ U.length-1-(A.erase a).length)
  omega

/-! ## Two common labels -/

private theorem cover (ca : Core U d P a) (cb : Core U d P b) :
    ∀ X, Family U d a b X → P X := by
  rintro X ⟨v,forbid⟩
  by_cases ax : a ∈ X
  · exact cb.2 X v (fun bx => forbid ⟨ax,bx⟩)
  · exact ca.2 X v ax

/-- With two distinct core labels, a gain within the ordinary
    individual-testing interval is possible only at its final size,
    and only when the last boundary increment was three. -/
theorem dense (nd : U.Nodup) (ca : Core U (d+1) P a) (cb : Core U (d+1) P b)
    (ne : a ≠ b) (hd : 1 ≤ d) (size : d+3 ≤ U.length) (inside : U.length ≤ B (d+1))
    (t : Tree h P) (better : h < M U.length (d+1)) :
    U.length = B (d+1) ∧ B (d+1) = B d+3 ∧ h = U.length-2 := by
  have cost := (B_iff (by omega) (by omega)).mpr inside
  have high := (B_growth hd (by omega : d ≤ d+1)).2
  have ge : B d + 2 < U.length := by
    apply Nat.lt_of_not_ge
    intro top
    have le := DistinguishedPair.lower nd ca.1 cb.1 ne hd (B_spec hd) size top t (cover ca cb)
    omega
  have := gain nd ca size t better
  omega

/-- A singleton cannot realize any improvement if the omitted sets
    share at least two distinct labels. -/
theorem no_singleton (nd : U.Nodup) (ca : Core U (d+1) P a) (cb : Core U (d+1) P b)
    (ne : a ≠ b) (hd : 1 ≤ d) (size : d+3 ≤ U.length)
    (hx : x ∈ U) (t : Opens h P [x]) : M U.length (d+1) ≤ h+1 := by
  apply Nat.le_of_not_gt
  intro better
  by_cases inside : U.length ≤ B (d+1)
  · obtain ⟨sz,eq,ht⟩ := dense nd ca cb ne hd size inside t.tree better
    have low := DistinguishedPair.no_singleton nd ca.1 cb.1 ne hd (B_spec hd)
      (by omega) hx (t.1.mono (fun X v => ⟨cover ca cb X v.1,v.2⟩))
    omega
  · have wide := sparse_open nd ca (by omega) (by omega) (A := [x]) (by simp)
      (List.cons_subset.mpr ⟨hx,List.nil_subset _⟩) t better
    have bound := List.length_erase_le (a := a) (l := [x])
    simp at bound
    omega

#print axioms gain
#print axioms first
#print axioms sparse_profile
#print axioms sparse_open
#print axioms dense
#print axioms no_singleton

end HHW.OmittedCore
