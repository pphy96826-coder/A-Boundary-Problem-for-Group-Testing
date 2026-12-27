import Budget.RainbowStability

/-!
# Cutting cross edges in a stable partition

Given a designated set Z, spend one vertex of Z on each inter-block
edge that meets Z. Every surviving inter-block edge certifies an
unused unit of the budget. The list of chosen vertices may repeat.
-/

namespace HHW.ExactPairs.Rainbow.Stability
open Graph Near

variable {G : Graph.Edges} {X A B I J Z F D : Labels} {C : Groups}
  {u v p r a b s t : Nat}

def burden (p : Nat) (C : Groups) := (C.map (fun H => offset H.length p)).sum

theorem burden_one (i : I ∈ C) (p : Nat) : offset I.length p ≤ burden p C := by
  induction C with
  | nil => simp at i
  | cons H C ih =>
    change _ ≤ offset H.length p + burden p C
    rcases List.mem_cons.mp i with rfl | m
    · omega
    · have := ih m
      omega

theorem burden_two (i : I ∈ C) (j : J ∈ C) (ne : I ≠ J) (p : Nat) :
    offset I.length p + offset J.length p ≤ burden p C := by
  induction C with
  | nil => simp at i
  | cons H C ih =>
    change _ ≤ offset H.length p + burden p C
    rcases List.mem_cons.mp i with rfl | m
    · have := burden_one ((List.mem_cons.mp j).resolve_left (Ne.symm ne)) p
      omega
    rcases List.mem_cons.mp j with rfl | n
    · have := burden_one m p
      omega
    · have := ih m n
      omega

theorem offset_bounds (s p : Nat) :
    2*p ≤ 2*s+offset s p ∧ 2*s ≤ 2*p+2+offset s p := by
  unfold offset
  by_cases le : s ≤ p
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
    have sz : z ≤ z*z := by
      by_cases pos : 1 ≤ z
      · have := Nat.mul_le_mul_right z pos
        omega
      omega
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_comm z s]
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : p+1 ≤ s)
    have sz : z ≤ z*z := by
      by_cases pos : 1 ≤ z
      · have := Nat.mul_le_mul_right z pos
        omega
      omega
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm z p]
    omega

private def Paid (Z F : Labels) (a b u v : Nat) :=
  u ∈ F ∨ v ∈ F ∨ (u ∉ Z ∧ v ∉ Z ∧ 2*F.length+a+2 ≤ b)

private theorem Paid.lift (h : Paid Z F a b u v) (sub : F ⊆ D)
    (le : 2*D.length+s+b ≤ 2*F.length+a+t) : Paid Z D s t u v := by
  rcases h with first | second | ⟨x,y,c⟩
  · exact .inl (sub first)
  · exact .inr (.inl (sub second))
  · exact .inr (.inr ⟨x,y,by omega⟩)

private theorem Paid.symm (h : Paid Z F a b u v) : Paid Z F a b v u := by
  rcases h with first | second | ⟨x,y,c⟩
  · exact .inr (.inl first)
  · exact .inl second
  · exact .inr (.inr ⟨y,x,c⟩)

private theorem row (Z : Labels) (u : Nat) (B : Labels) :
    ∃ F : Labels, F ⊆ Z ∧ F.length ≤ B.length ∧
      ∀ v ∈ B, Paid Z F 0 (2*B.length) u v := by
  induction B with
  | nil => exact ⟨[],by simp⟩
  | cons v B ih =>
    obtain ⟨F,sub,low,hit⟩ := ih
    by_cases ux : u ∈ Z
    · refine ⟨[u],by simp [ux],by simp,fun w _ => .inl (.head _)⟩
    by_cases vx : v ∈ Z
    · refine ⟨v::F,List.cons_subset.mpr ⟨vx,sub⟩,by simpa using low,?_⟩
      intro w m
      rcases List.mem_cons.mp m with rfl | n
      · exact .inr (.inl (.head _))
      · exact (hit _ n).lift (List.subset_cons_of_subset _ (List.Subset.refl _))
          (by simp only [List.length_cons]; omega)
    refine ⟨F,sub,by rw [List.length_cons]; omega,?_⟩
    intro w m
    rcases List.mem_cons.mp m with rfl | n
    · exact .inr (.inr ⟨ux,vx,by rw [List.length_cons]; omega⟩)
    · exact (hit _ n).lift (List.Subset.refl _) (by rw [List.length_cons]; omega)

private theorem crossing (G : Graph.Edges) (Z A B : Labels) :
    ∃ F : Labels, F ⊆ Z ∧ F.length ≤ incidences G A B ∧
      ∀ u ∈ A, ∀ v ∈ B, v ∈ neighbours u G → Paid Z F 0 (2*incidences G A B) u v := by
  induction A with
  | nil => exact ⟨[],by simp⟩
  | cons x A ih =>
    obtain ⟨F,sub,low,hit⟩ := ih
    obtain ⟨D,sub',low',hit'⟩ :=
      row Z x ((neighbours x G).filter (fun v => decide (v ∈ B)))
    change D.length ≤ degree G B x at low'
    have split : incidences G (x::A) B = degree G B x + incidences G A B := rfl
    rw [split]
    refine ⟨D++F,List.append_subset.mpr ⟨sub',sub⟩,by rw [List.length_append]; omega,?_⟩
    intro u m v n edge
    rcases List.mem_cons.mp m with rfl | k
    · have step : Paid Z D 0 (2*degree G B u) u v :=
        hit' v (List.mem_filter.mpr ⟨edge,decide_eq_true n⟩)
      exact step.lift (List.subset_append_left ..) (by rw [List.length_append]; omega)
    · exact (hit u k v n edge).lift (List.subset_append_right ..)
        (by rw [List.length_append]; omega)

private theorem cover_crossings (G : Graph.Edges) (Z : Labels) (C : Groups) (p : Nat) :
    ∃ F : Labels, F ⊆ Z ∧ 2*F.length + burden p C ≤ cost G p C ∧
      ∀ I ∈ C, ∀ J ∈ C, I ≠ J → ∀ u ∈ I, ∀ v ∈ J, v ∈ neighbours u G →
        Paid Z F (burden p C) (cost G p C) u v := by
  induction C with
  | nil => exact ⟨[],by simp [burden,cost]⟩
  | cons H C ih =>
    obtain ⟨F,sub,low,hit⟩ := ih
    obtain ⟨D,sub',low',hit'⟩ := crossing G Z H C.flatten
    have eq : burden p (H::C) = offset H.length p + burden p C := rfl
    rw [cost,eq]
    refine ⟨D++F,List.append_subset.mpr ⟨sub',sub⟩,by rw [List.length_append]; omega,?_⟩
    intro I i J j ne u um v vm edge
    rcases List.mem_cons.mp i with rfl | m
    · have b := (List.mem_cons.mp j).resolve_left (Ne.symm ne)
      exact (hit' u um v (group_mem b vm) edge).lift (List.subset_append_left ..)
        (by rw [List.length_append]; omega)
    rcases List.mem_cons.mp j with rfl | n
    · exact (hit' v vm u (group_mem m um) (adj_symm edge)).symm.lift
        (List.subset_append_left ..) (by rw [List.length_append]; omega)
    · exact (hit I m J n ne u um v vm edge).lift (List.subset_append_right ..)
        (by rw [List.length_append]; omega)

/-- Pick vertices only from Z. Every surviving cross edge has both
    endpoints outside Z and witnesses a spare unit of the edge budget. -/
theorem Partition.cut (t : Partition G X r p C) (_nd : X.Nodup) (Z : Labels) :
    ∃ F : Labels, F ⊆ Z ∧ 2*F.length + burden p C ≤ slack G X r p ∧
      ∀ I ∈ C, ∀ J ∈ C, I ≠ J → ∀ u ∈ I, ∀ v ∈ J, v ∈ neighbours u G →
        u ∈ F ∨ v ∈ F ∨ (u ∉ Z ∧ v ∉ Z ∧ 2*F.length + burden p C + 2 ≤ slack G X r p) := by
  rw [← t.account]
  exact cover_crossings G Z C p

#print axioms burden_one
#print axioms burden_two
#print axioms offset_bounds
#print axioms Partition.cut

end HHW.ExactPairs.Rainbow.Stability
