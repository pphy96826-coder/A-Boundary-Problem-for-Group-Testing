import Budget.RainbowHinge
import Budget.RainbowWeighted
import Budget.RainbowCost

/-! # Extract the unique class with independence number two -/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (Independent neighbours)

variable {n g d q ρ : Nat} {t : Frame n g} {H : Labels}

/-- The localized packing has no missing pivots, so its pivots form a panel. -/
theorem input_panel (s : Input t d q ρ) : Nonempty (Panel t) := by
  have zsub : t.Z ⊆ t.A := (List.filter_sublist ..).subset
  have zlen : t.Z.length ≤ g :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq t.lastLabels)
  obtain ⟨P,p,le,line⟩ := localized_packing zlen t.loopless t.simple t.initial.2.1
    t.parts (t.stable.subset zsub) t.support q
  have full : P.length = g := by
    apply Nat.le_antisymm le
    apply Nat.le_of_not_lt
    intro small
    have loss := Nat.mul_le_mul_right (q*(q-1)) (by omega : 1 ≤ g-P.length)
    have strict := localized_strict s.hq s.hr s.special
    have cap := s.cap
    omega
  exact ⟨⟨P.map Prod.fst,p.nd,fun _ h => (mem_meet.mp (p.inside h)).2,
    fun _ h => (mem_meet.mp (p.inside h)).1,by rw [List.length_map,full],p.ind⟩⟩

namespace Panel

/-- Replacing the representatives of one class by any larger independent
    subset of that class would increase the panel beyond the support of Y. -/
theorem local_support (w : Panel t) (m : H ∈ t.B) :
    Near.Support t.G (meet H t.Y) (meet H w.W).length := by
  intro V nv sub iv
  have rem : minus w.W (meet H w.W) ⊆ w.W := (List.filter_sublist ..).subset
  have avoid : Avoid H (minus w.W (meet H w.W)) :=
    fun _ i j => (mem_minus.mp j).2 (mem_meet.mpr ⟨i,rem j⟩)
  have inH : V ⊆ H := fun _ h => (mem_meet.mp (sub h)).1
  have inY : V ⊆ t.Y := fun _ h => (mem_meet.mp (sub h)).2
  have clean := (avoid.subset inH (List.Subset.refl _)).nd nv (List.Pairwise.filter _ w.clean)
  have stable := independent_join iv (w.stable.subset rem) (fun _ i _ j e =>
    avoid _ (t.same_clique m (inH i) (w.later (rem j)) (t.old _ _ e)) j)
  have bound := t.support _ clean (List.append_subset.mpr ⟨inY,rem.trans w.earlier⟩) stable
  rw [List.length_append] at bound
  have width := w.width
  have len := minus_add w.clean (meet H w.W)
  omega

theorem hinge (w : Panel t) : ∃ M R, Hinge t M R := by
  obtain ⟨M,m,two⟩ := w.merged
  let R := t.B.erase M
  have parts : t.B.Perm (M::R) := List.perm_cons_erase m
  have sub : R ⊆ t.B := fun _ h => parts.symm.subset (.tail _ h)
  have rest := w.load sub
  have whole := meet_perm parts.flatten w.W
  rw [meet_size t.terminal.2.1 w.clean w.later,w.width,List.flatten_cons,
    meet_append,List.length_append] at whole
  have count := parts.length_eq
  rw [List.length_cons] at count
  have colors := t.lastColors
  refine ⟨M,R,parts,?_,?_,?_,?_⟩
  · intro H h
    obtain ⟨i,p⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (w.fill h))
    obtain ⟨a,b⟩ := mem_meet.mp p
    exact List.ne_nil_of_mem (mem_meet.mpr ⟨a,w.earlier b⟩)
  · have nd := meet_nd (member_nd t.terminal.2.1 m) w.W
    obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil (meet M w.W)
      (List.length_pos_iff.mp (by omega))
    have len := List.length_erase_of_mem mi
    obtain ⟨j,mj⟩ := List.exists_mem_of_ne_nil ((meet M w.W).erase i)
      (List.length_pos_iff.mp (by omega))
    obtain ⟨ne,mj⟩ := nd.mem_erase_iff.mp mj
    obtain ⟨im,iw⟩ := mem_meet.mp mi
    obtain ⟨jm,jw⟩ := mem_meet.mp mj
    exact ⟨i,mem_meet.mpr ⟨im,w.earlier iw⟩,j,mem_meet.mpr ⟨jm,w.earlier jw⟩,
      ne.symm,w.stable _ iw _ jw⟩
  · rw [← show (meet M w.W).length=2 by omega]
    exact w.local_support m
  intro H h i hi j hj ne
  have split := List.perm_cons_erase h
  have tail := w.load (U:=R.erase H) (fun _ k => sub (split.symm.subset (.tail _ k)))
  have len := split.length_eq
  rw [List.length_cons] at len
  have balance := meet_perm split.flatten w.W
  rw [List.flatten_cons,meet_append,List.length_append] at balance
  apply Classical.byContradiction
  intro miss
  have pair : Independent t.G [i,j] := by
    apply Graph.Independent.cons t.loopless
    · apply Graph.Independent.cons t.loopless <;> simp [Independent]
    simpa using miss
  have bound := w.local_support (sub h) [i,j] (by simp [ne]) (by simp [hi,hj]) pair
  simp only [List.length_cons,List.length_nil] at bound
  omega

end Panel

theorem input_hinge (s : Input t d q ρ) : ∃ M R, Hinge t M R := by
  obtain ⟨w⟩ := input_panel s
  exact w.hinge

#print axioms input_hinge

end HHW.ExactPairs.Rainbow.Terminal
