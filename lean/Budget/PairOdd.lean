import Budget.PairScan

/-!
# Completing the two-item bound on the line n = 2d − 1

The two tests involving the middle label may both be positive. Then the
three middle labels contain two defectives and the outer pairs have exactly
one defective each. Three cross-tests determine the orientations of two
outer pairs. With a known good item, r additional tests suffice.
-/

namespace HHW.ExactPairs

open HHW.Lower (Touch)

namespace Odd

variable {P : List Nat → Prop} {X : List Nat} {r i a b h : Nat}

private def Packed (r : Nat) (X : List Nat) : Prop :=
  Opened r X ∧ Touch [r+1,r] X ∧ Touch [r+1,r+2] X

private theorem orientation (hx : Packed r X) (hi : i < r) :
    high r i ∈ X ↔ i ∉ X := by
  have center : ∃ u v, u ∈ X ∧ v ∈ X ∧ u ≠ v ∧
      r ≤ u ∧ u ≤ r+2 ∧ r ≤ v ∧ v ≤ r+2 := by
    have a := hx.1.2 r (Nat.zero_le _) (by omega)
    rw [show 2*r+3-r-1 = r+2 by omega] at a
    have b := hx.2.1
    have c := hx.2.2
    rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch] at b c
    simp [Touch] at b c
    by_cases mid : r+1 ∈ X
    · rcases a with lo | top
      · exact ⟨r+1,r,mid,lo,by omega,by omega,by omega,by omega,by omega⟩
      · exact ⟨r+1,r+2,mid,top,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨r,r+2,b.resolve_left mid,c.resolve_left mid,
        by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨u,v,ux,vx,ne,hu,hu',hv,hv'⟩ := center
  let Y := (X.erase u).erase v
  have nd := hx.1.1.1
  have keep (j : Nat) (out : j < r ∨ r+2 < j) : j ∈ Y ↔ j ∈ X := by
    rw [show Y = _ from rfl,(nd.erase u).mem_erase_iff,nd.mem_erase_iff]
    exact ⟨fun h => h.2.2,fun h => ⟨by omega,by omega,h⟩⟩
  have small : Sweep.Marked (2*r+3) r r 0 Y := by
    have remain := nd.mem_erase_iff.mpr ⟨Ne.symm ne,vx⟩
    refine ⟨⟨(nd.erase u).erase v, ?_, ?_, by simp⟩, ?_⟩
    · exact fun _ m => hx.1.1.2.1 (List.erase_subset (List.erase_subset m))
    · unfold Y
      rw [List.length_erase_of_mem remain,List.length_erase_of_mem ux,hx.1.1.2.2.1]
      omega
    · intro j low lt
      rw [keep j (.inl lt),keep _ (.inr (by omega))]
      exact hx.1.2 j low (by omega)
  have ans := Orient.opposite (by omega) small hi
  rw [keep _ (.inr (by omega)),keep i (.inl hi)] at ans
  exact ans

/-- Membership agreement everywhere except one coordinate is enough
because each input has the same number of defectives. -/
private theorem determine {Y : List Nat} (hx : Packed r X) (hy : Packed r Y)
    (same : ∀ i, i ≤ r+1 → (i ∈ X ↔ i ∈ Y)) : X.Perm Y := by
  have agree (j : Nat) (lt : j < 2*r+3) (ne : j ≠ r+2) : j ∈ X ↔ j ∈ Y := by
    by_cases low : j ≤ r+1
    · exact same j low
    let i := 2*r+3-j-1
    have hi : i < r := by omega
    have eq : high r i = j := by unfold high; omega
    rw [← eq,orientation hx hi,orientation hy hi,same i (by omega)]
  have len := hx.1.1.2.2.1.trans hy.1.1.2.2.1.symm
  by_cases mem : r+2 ∈ Y
  · apply perm_of_size hx.1.1.1 hy.1.1.1 _ len
    intro i ix
    by_cases ne : i = r+2
    · exact ne.symm ▸ mem
    · exact (agree i (List.mem_range.mp (hx.1.1.2.1 ix)) ne).mp ix
  · apply List.Perm.symm
    apply perm_of_size hy.1.1.1 hx.1.1.1 _ len.symm
    intro i iy
    have ne : i ≠ r+2 := fun eq => mem (eq ▸ iy)
    exact (agree i (List.mem_range.mp (hy.1.1.2.1 iy)) ne).mpr iy

private theorem finish (hr : 2 ≤ r) (ha : a = 0 ∨ a = high r 0)
    (hb : b = 1 ∨ b = high r 1) (enough : r ≤ h)
    (base : ∀ X, P X → Packed r X)
    (ok : ∀ X, P X → a ∉ X ∧ b ∉ X) : Tree (2*r+3) h P := by
  have ha' : a < 2*r+3 := by unfold high at ha; omega
  apply padded ha' (fun X hx => (base X hx).1.1.2.1) (fun X hx => (ok X hx).1)
  apply Budget.Tree.lift (h := 0+(List.range' 2 r).length) _ (by rw [List.length_range']; omega)
  apply probe
  intro R sub agree
  apply Budget.Tree.leaf
  intro X Y hx hy
  have px := base X (sub X hx)
  have py := base Y (sub Y hy)
  apply determine px py
  intro i top
  have ax := (ok X (sub X hx)).1
  have ay := (ok Y (sub Y hy)).1
  have bx := (ok X (sub X hx)).2
  have by' := (ok Y (sub Y hy)).2
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | lo
  · rcases ha with rfl | rfl
    · simp [ax,ay]
    · rw [orientation px (by omega)] at ax
      rw [orientation py (by omega)] at ay
      simp at ax ay
      simp [ax,ay]
  · rcases hb with rfl | rfl
    · simp [bx,by']
    · rw [orientation px (by omega)] at bx
      rw [orientation py (by omega)] at by'
      simp at bx by'
      simp [bx,by']
  · exact agree X Y hx hy i (List.mem_range'.mpr ⟨i-2,by omega,by omega⟩)

private theorem cross (hr : 2 ≤ r) (ha : a = 0 ∨ a = high r 0)
    (hb : b = 1 ∨ b = high r 1) (enough : r ≤ h)
    (base : ∀ X, P X → Packed r X)
    (next : Tree (2*r+3) h (fun X => P X ∧ (a ∈ X ∨ b ∈ X))) :
    Tree (2*r+3) (h+1) P := by
  have ha' := ha
  have hb' := hb
  unfold high at ha' hb'
  refine Tree.ask a b (by omega) (by omega) (by omega) ?_ ?_
  · apply finish hr ha hb enough (fun X hx => base X hx.1)
    exact fun X hx => ⟨fun m => hx.2 ⟨a,m,by simp⟩,fun m => hx.2 ⟨b,m,by simp⟩⟩
  · apply next.mono
    rintro X ⟨hx,z,zx,zq⟩
    rcases List.mem_cons.mp zq with rfl | zb
    · exact ⟨hx,.inl zx⟩
    · exact ⟨hx,.inr ((List.mem_singleton.mp zb) ▸ zx)⟩

private theorem crowded (hr : 2 ≤ r) : Tree (2*r+3) (r+3) (Packed r) := by
  refine cross hr (.inl rfl) (.inl rfl) (by omega) (fun _ hx => hx) ?_
  refine cross hr (.inl rfl) (.inr rfl) (by omega) (fun _ hx => hx.1) ?_
  refine cross hr (.inr rfl) (.inl rfl) (by omega) (fun _ hx => hx.1.1) ?_
  refine finish hr (.inr rfl) (.inr rfl) (Nat.le_refl _) (fun _ hx => hx.1.1.1) ?_
  rintro X ⟨⟨⟨hx,h₁⟩,h₂⟩,h₃⟩
  have a := orientation hx (by omega : 0 < r)
  have b := orientation hx (by omega : 1 < r)
  have first : 0 ∈ X := h₁.elim id (fun j => h₂.resolve_right (fun y => b.mp y j))
  have last : high r 0 ∉ X := fun h => a.mp h first
  exact ⟨last,fun h => b.mp h (h₃.resolve_left last)⟩

/-- Test the middle label with each member of the innermost pair. -/
theorem middle (hr : 2 ≤ r) :
    Tree (2*r+3) (max (r+(r+3)/2-1) (r+3)+2) (Opened r) := by
  refine .ask (r+1) r (by omega) (by omega) (by omega) ?_ ?_
  · apply Tree.lift (h := r+(r+3)/2-1) _ (by omega)
    exact clear_center hr (y := r+2) (.inl ⟨rfl,rfl⟩) (fun _ hx => hx.1) (fun _ hx => hx.2)
  · refine .ask (r+1) (r+2) (by omega) (by omega) (by omega) ?_ ?_
    · apply Tree.lift (h := r+(r+3)/2-1) _ (by omega)
      exact clear_center hr (y := r) (.inr ⟨rfl,rfl⟩) (fun _ hx => hx.1.1) (fun _ hx => hx.2)
    · apply Tree.mono ((crowded hr).lift (by omega : r+3 ≤ max (r+(r+3)/2-1) (r+3)))
      exact fun X hx => ⟨hx.1.1,hx.1.2,hx.2⟩

theorem solve (hr : 2 ≤ r) (p : (2*r+3+3*(r+2))/2-1 ≤ h) (cost : 2*r+6 ≤ h) :
    Solvable (2*r+3) (r+2) h :=
  of_last (by omega : r+1 ≤ r+2) (by omega) p ((middle hr).lift (by omega))

end Odd

/-- One more defective than good is allowed as soon as d ≥ 7. -/
theorem formula_odd {d : Nat} (hd : 7 ≤ d) :
    Exact (2*d-1) d ((2*d-1+3*d)/2-1) := by
  refine ⟨?_, fun t ht s => Nat.not_le_of_gt ht (lower (by omega) (by omega) s)⟩
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
  rw [show 2*(r+2)-1 = 2*r+3 by omega]
  exact Odd.solve (by omega) (Nat.le_refl _) (by omega)

/-- The same construction costs at most 2d+2 tests at the three smaller
counts. This upper bound alone does not decide optimality there. -/
theorem odd_small_upper {d : Nat} (hd : 4 ≤ d) (small : d ≤ 6) :
    Solvable (2*d-1) d (2*d+2) := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
  rw [show 2*(r+2)-1 = 2*r+3 by omega]
  exact Odd.solve (by omega) (by omega) (by omega)

#print axioms formula_odd
#print axioms odd_small_upper

end HHW.ExactPairs
