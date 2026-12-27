import Budget.RainbowMarked

/-!
# A weighted supporting line with two independence bounds

Marking the vertices outside U controls the number of unmarked
pivots. In particular, when Z is independent we can mark just its
neighbours in the complement C. A shortfall of one pivot costs at
least choose(q,2) extra edges in the induced graph on Y = Z ∪ C.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph Near Stability

private theorem marks (X U : Labels) :
    total X (fun i => if i ∈ U then 0 else 1) = (minus X U).length := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    by_cases yes : x ∈ U <;> simp [yes,minus,total] at ih ⊢ <;> omega

/-- Two nested independence bounds in a single supporting inequality. -/
theorem weighted {E : Graph.Edges} {X U : Labels} {r s : Nat}
    (loop : Loopless E) (simple : ∀ v, (neighbours v E).Nodup)
    (nd : X.Nodup) (_sub : U ⊆ X)
    (bound : Support E X r) (smaller : Support E U s) (q : Nat) :
    2*X.length*q ≤ total X (degree E X)+2*(minus X U).length +
      r*(q*(q-1))+2*s*q := by
  let w := fun i => if i ∈ U then 0 else 1
  have binary : ∀ i, w i ≤ 1 := by intro i; unfold w; split <;> omega
  have clear : Support E (Marked.free w X) s := by
    intro Y ny sy iy
    have su : Y ⊆ U := by
      intro j m
      have a := of_decide_eq_true (List.mem_filter.mp (sy m)).2
      simpa [w] using a
    exact smaller _ ny su iy
  obtain ⟨P,t⟩ := Marked.peel loop simple nd binary
  obtain ⟨lo,hi⟩ := t.bounds bound clear
  have acct := t.account q
  have le₁ := Nat.mul_le_mul_right (q*(q-1)) lo
  have le₂ := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 hi)
  have wt : total X w = (minus X U).length := marks X U
  rw [wt] at acct
  rw [Nat.mul_assoc 2 X.length q]
  unfold incidences at acct
  omega

/-- A vertex carries a mark exactly when it has a neighbour in Z. -/
def contactFlag (G : Graph.Edges) (Z : Labels) (v : Nat) :=
  if degree G Z v = 0 then 0 else 1

theorem localized_charged {G : Graph.Edges} {Y Z C : Labels} {g : Nat}
    (hg : Z.length ≤ g) (loop : Loopless G)
    (simple : ∀ v, (neighbours v G).Nodup) (clean : Y.Nodup)
    (part : (Z++C).Perm Y) (ind : Independent G Z) (bound : Support G Y g)
    (q : Nat) :
    ∃ P : Marked.Steps, Marked.Packing G C (contactFlag G Z) P ∧ P.length ≤ g ∧
      2*Y.length*q + Marked.penalty (contactFlag G Z) q P + Marked.losses G P +
        (g-P.length)*(q*(q-1)) ≤ total Y (degree G Y)+g*(q*(q+1)) := by
  obtain ⟨nz,nc,sep⟩ := nodup_split (part.symm.nodup clean)
  let w := contactFlag G Z
  have binary : ∀ i, w i ≤ 1 := by intro i; unfold w contactFlag; split <;> omega
  have cx : C ⊆ Y := (List.subset_append_right ..).trans part.subset
  have center : Support G C g := fun _ nv sub iv => bound _ nv (sub.trans cx) iv
  have clear : Support G (Marked.free w C) (g-Z.length) := by
    intro V nv sub iv
    have vc : V ⊆ C := sub.trans (List.filter_sublist ..).subset
    have dis : Avoid Z V := fun i m n => sep _ m (vc n)
    have dom : Z++V ⊆ Y := by
      apply List.Subset.trans _ part.subset
      exact List.append_subset.mpr ⟨List.subset_append_left ..,
        vc.trans (List.subset_append_right ..)⟩
    have miss (i : Nat) (m : i ∈ V) (j : Nat) (k : j ∈ Z)
        (edge : j ∈ neighbours i G) : False := by
      have eq := of_decide_eq_true (List.mem_filter.mp (sub m)).2
      have pos : 0 < degree G Z i :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨edge,decide_eq_true k⟩)
      simp [w,contactFlag,Nat.ne_of_gt pos] at eq
    have both : Independent G (Z++V) := by
      intro i m j k edge
      rcases List.mem_append.mp m with iz | vi <;> rcases List.mem_append.mp k with jz | vj
      · exact ind _ iz _ jz edge
      · exact miss _ vj _ iz (adj_symm edge)
      · exact miss _ vi _ jz edge
      · exact iv _ vi _ vj edge
    have := bound _ (dis.nd nz nv) dom both
    rw [List.length_append] at this
    omega
  obtain ⟨P,t⟩ := Marked.peel loop simple nc binary
  obtain ⟨lo,hi⟩ := t.bounds center clear
  refine ⟨P,t,lo,?_⟩
  have le : total C w ≤ incidences G C Z := (Turan.total_compare
    (g:=degree G Z) (fun i _ => by unfold w contactFlag; split <;> omega)).1
  have edges := separate simple part clean
  rw [transpose simple nz nc] at edges
  have len := part.length_eq
  rw [List.length_append] at len
  have qty : 2*Y.length*q = 2*Z.length*q+2*(C.length*q) := by
    rw [←len,Nat.mul_add,Nat.add_mul,Nat.mul_assoc 2 C.length]
  have free : 2*(Marked.free w (P.map Prod.fst)).length*q + 2*Z.length*q ≤ 2*g*q := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right q (by omega)
  have left : P.length*(q*(q-1))+(g-P.length)*(q*(q-1))=g*(q*(q-1)) := by
    rw [←Nat.add_mul,Nat.add_sub_of_le lo]
  have right : g*(q*(q+1))=g*(q*(q-1))+2*g*q := by
    rw [Marked.slopes,Nat.mul_add g,Nat.mul_left_comm g 2 q, Nat.mul_assoc 2 g q]
  have paid := t.charged q
  change _ + Marked.penalty w q P + Marked.losses G P + _ ≤ incidences G Y Y + _
  omega

theorem localized_packing {G : Graph.Edges} {Y Z C : Labels} {g : Nat}
    (hg : Z.length ≤ g) (loop : Loopless G)
    (simple : ∀ v, (neighbours v G).Nodup) (clean : Y.Nodup)
    (part : (Z++C).Perm Y) (ind : Independent G Z) (bound : Support G Y g)
    (q : Nat) :
    ∃ P : Marked.Steps, Marked.Packing G C (contactFlag G Z) P ∧ P.length ≤ g ∧
      2*Y.length*q + Marked.penalty (contactFlag G Z) q P +
        (g-P.length)*(q*(q-1)) ≤ total Y (degree G Y)+g*(q*(q+1)) := by
  obtain ⟨P,t,lo,hi⟩ := localized_charged hg loop simple clean part ind bound q
  exact ⟨P,t,lo,by omega⟩

/-- A lost pivot forces a full singleton-block penalty. -/
theorem localized {G : Graph.Edges} {Y Z C : Labels} {g : Nat}
    (hg : Z.length≤g) (loop : Loopless G) (simple : ∀ v, (neighbours v G).Nodup)
    (clean : Y.Nodup) (part : (Z++C).Perm Y) (ind : Independent G Z)
    (bound : Support G Y g) (small : Support G C (g-1)) (q : Nat) (hg1 : 1≤g) :
    2*Y.length*q + q*(q-1) ≤ total Y (degree G Y)+g*(q*(q+1)) := by
  obtain ⟨P,t,_,le⟩ := localized_packing hg loop simple clean part ind bound q
  have sz := small _ t.nd t.inside t.ind
  rw [List.length_map] at sz
  have := Nat.mul_le_mul_right (q*(q-1)) (by omega : 1 ≤ g-P.length)
  omega

#print axioms weighted
#print axioms localized_charged
#print axioms localized_packing
#print axioms localized

end HHW.ExactPairs.Rainbow.Terminal
