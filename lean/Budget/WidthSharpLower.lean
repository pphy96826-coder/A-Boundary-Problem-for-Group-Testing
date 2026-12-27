import Budget.WidthSharpBase

/-!
# A weighted path through the two families

Assign weight L to each A and one to each B. A query within the core
can isolate at most its size in B candidates. A query meeting an external
item isolates at most one candidate of either kind. Following the other
child gives two bounds by taking L to be w and then min(w,2).
-/

namespace HHW.Budget.WidthSharp

open Lower (Touch)

variable {s a i j w b z h L C : Nat} {P : List Nat → Prop} {I J q : List Nat}

theorem probeA (hi : i < a) :
    Touch [s+i] (badA s a j) ↔ i ≠ j := by
  simp only [Touch,List.mem_singleton,exists_eq_right,mem_badA]
  omega

theorem probeB (hi : i < s) (hj : j < s) :
    Touch [s+a+i] (badB s a j) ↔ i ≠ j := by
  simp only [Touch,List.mem_singleton,exists_eq_right,mem_badB hj]
  omega

theorem missA : ¬ Touch (List.range s) (badA s a i) := by
  rintro ⟨x,mem,lt⟩
  have := (mem_badA.mp mem).1
  have := List.mem_range.mp lt
  omega

theorem hitB (hi : i < s) : Touch (List.range s) (badB s a i) :=
  ⟨i,(mem_badB hi).mpr (.inl rfl),List.mem_range.mpr hi⟩

private theorem singleton_bound {f : Nat → List Nat} {t : Nat}
    (nd : I.Nodup) (ok : ∀ i ∈ I, i < t ∧ P (f i))
    (inj : ∀ i j, i < t → j < t → (f i).Perm (f j) → i = j)
    (one : ∀ X Y, P X → P Y → X.Perm Y) : I.length ≤ 1 := by
  cases I with
  | nil => decide
  | cons i rest =>
    have sub : i :: rest ⊆ [i] := by
      intro j hj
      obtain ⟨hi,pi⟩ := ok i List.mem_cons_self
      obtain ⟨lt,pj⟩ := ok j hj
      exact List.mem_singleton.mpr (inj j i lt hi (one _ _ pj pi))
    exact nd.length_le_of_subset sub

private theorem leaf_weight (lo : 1 ≤ L)
    (ni : I.Nodup) (nj : J.Nodup)
    (stars : ∀ i ∈ I, i < a ∧ P (badA s a i))
    (extras : ∀ j ∈ J, j < s ∧ P (badB s a j))
    (one : ∀ X Y, P X → P Y → X.Perm Y) : L*I.length+J.length ≤ L := by
  have ia := singleton_bound ni stars (by
    intro i j hi _ eq
    apply Classical.byContradiction
    intro ne
    have m : s+i ∈ badA s a j := mem_badA.mpr (by omega)
    exact (mem_badA.mp (eq.symm.subset m)).2.2 rfl) one
  have jb := singleton_bound nj extras (by
    intro i j hi hj eq
    have m : i ∈ badB s a i := (mem_badB hi).mpr (.inl rfl)
    have := (mem_badB hj).mp (eq.subset m)
    omega) one
  cases I with
  | nil => simp; omega
  | cons i xs =>
    cases J with
    | nil =>
      have := Nat.mul_le_mul_left L ia
      rw [Nat.mul_one] at this
      exact this
    | cons j ys =>
      obtain ⟨_,pi⟩ := stars i List.mem_cons_self
      obtain ⟨lt,pj⟩ := extras j List.mem_cons_self
      have m := (one _ _ pj pi).subset ((mem_badB lt).mpr (.inl rfl))
      have := (mem_badA.mp m).1
      omega

private theorem erase_le (I : List Nat) (i : Nat) :
    I.length ≤ (I.erase i).length + 1 := by
  by_cases m : i ∈ I
  · rw [List.length_erase_of_mem m]
    omega
  · rw [List.erase_of_not_mem m]
    omega

private theorem filter_le (nd : J.Nodup) (q : List Nat) :
    J.length ≤ (J.filter fun j => !(decide (j ∈ q))).length + q.length := by
  let f := fun j => decide (j ∈ q)
  have len := (List.filter_append_perm f J).length_eq
  rw [List.length_append] at len
  have sub : J.filter f ⊆ q := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have := (nd.sublist (List.filter_sublist ..)).length_le_of_subset sub
  exact Nat.le_trans (Nat.le_of_eq len.symm)
    (by rw [Nat.add_comm]; exact Nat.add_le_add_left this _)

private theorem weight (t : JointTree w b z h P)
    (lo : 1 ≤ L) (basic : min w 2 ≤ L) (wide : w ≤ L+C ∨ z = 0)
    (ni : I.Nodup) (nj : J.Nodup)
    (stars : ∀ i ∈ I, i < a ∧ P (badA s a i))
    (extras : ∀ j ∈ J, j < s ∧ P (badB s a j)) :
    L*I.length+J.length ≤ L*(h+1)+C*b := by
  induction t generalizing I J with
  | leaf one =>
    have bound := leaf_weight lo ni nj stars extras one
    rw [Nat.mul_add,Nat.mul_one]
    omega
  | @ask b z c r h P q width cost pos small _ _ no yes =>
    have gain : q.length ≤ L+C*(b-c) := by
      rcases small with few | charged
      · omega
      · have le : C ≤ C*(b-c) := by
          have := Nat.mul_le_mul_left C (by omega : 1 ≤ b-c)
          rwa [Nat.mul_one] at this
        omega
    have split : C*(b-c)+C*c = C*b := by rw [← Nat.mul_add,Nat.sub_add_cancel cost]
    have width' : w ≤ L+C ∨ r = 0 := by omega
    rw [Nat.mul_add L (h+1),Nat.mul_one]
    by_cases outside : ∃ x ∈ q, s ≤ x ∧ x < 3*s+a
    · obtain ⟨x,xq,xlo,xhi⟩ := outside
      by_cases privateItem : x < s+a
      · have sub := yes width' (ni.erase (x-s)) nj (by
          intro i m
          obtain ⟨ne,mi⟩ := ni.mem_erase_iff.mp m
          obtain ⟨lt,hp⟩ := stars i mi
          exact ⟨lt,hp,x,mem_badA.mpr (by omega),xq⟩) (by
          intro j m
          obtain ⟨lt,hp⟩ := extras j m
          exact ⟨lt,hp,x,(mem_badB lt).mpr (by omega),xq⟩)
        have loss := Nat.mul_le_mul_left L (erase_le I (x-s))
        rw [Nat.mul_add,Nat.mul_one] at loss
        omega
      · let y := if x < 2*s+a then x-(s+a) else x-(2*s+a)
        have sub := yes width' ni (nj.erase y) (by
          intro i m
          obtain ⟨lt,hp⟩ := stars i m
          exact ⟨lt,hp,x,mem_badA.mpr (by omega),xq⟩) (by
          intro j m
          obtain ⟨ne,mj⟩ := nj.mem_erase_iff.mp m
          obtain ⟨lt,hp⟩ := extras j mj
          refine ⟨lt,hp,x,(mem_badB lt).mpr ?_,xq⟩
          unfold y at ne
          split at ne <;> omega)
        have loss := erase_le J y
        omega
    · have sub := no (J := J.filter (fun j => !(decide (j ∈ q)))) wide ni
        (nj.sublist (List.filter_sublist ..)) (by
        intro i m
        obtain ⟨lt,hp⟩ := stars i m
        refine ⟨lt,hp,?_⟩
        rintro ⟨x,mem,xq⟩
        obtain ⟨xlo,xhi,_⟩ := mem_badA.mp mem
        exact outside ⟨x,xq,xlo,xhi⟩) (by
        intro j m
        obtain ⟨mj,out⟩ := List.mem_filter.mp m
        have ne : j ∉ q := by simpa using out
        obtain ⟨lt,hp⟩ := extras j mj
        refine ⟨lt,hp,?_⟩
        rintro ⟨x,mem,xq⟩
        rcases (mem_badB lt).mp mem with rfl | ⟨xlo,xhi,_⟩
        · exact ne xq
        · exact outside ⟨x,xq,xlo,xhi⟩)
      have loss := filter_le nj q
      omega

/-- At most b blocks may be longer than two. If no positive charge is
allowed then every usable block has length at most two. -/
def allowance (b z : Nat) := if z = 0 then 0 else b

def fits (w b z t s : Nat) : Prop :=
  s ≤ w*t ∧ s ≤ min w 2*t + (w-min w 2)*allowance b z

theorem lower (hw : 1 ≤ w) (t : JointTree w b z h (family s a)) :
    fits w b z (h+1-a) s := by
  have aux : ∀ L C, 1 ≤ L → min w 2 ≤ L → (w ≤ L+C ∨ z = 0) →
      L*a+s ≤ L*(h+1)+C*b := by
    intro L C lo basic wide
    have le := weight t lo basic wide (List.nodup_range (n := a)) (List.nodup_range (n := s))
      (fun _ m => ⟨List.mem_range.mp m,validA (List.mem_range.mp m)⟩)
      (fun _ m => ⟨List.mem_range.mp m,validB (List.mem_range.mp m)⟩)
    simpa only [List.length_range] using le
  have bound := aux w 0 hw (by omega) (by omega)
  rw [Nat.zero_mul] at bound
  have ha : a ≤ h+1 := by
    apply Nat.le_of_mul_le_mul_left _ hw
    omega
  unfold fits allowance
  rw [Nat.mul_sub,Nat.mul_sub]
  have nonneg := Nat.mul_le_mul_left (min w 2) ha
  by_cases zero : z = 0
  · rw [if_pos zero,Nat.mul_zero]
    have le := aux (min w 2) 0 (by omega) (by omega) (.inr zero)
    rw [Nat.zero_mul] at le
    omega
  · rw [if_neg zero]
    have le := aux (min w 2) (w-min w 2) (by omega) (by omega) (by omega)
    omega

end HHW.Budget.WidthSharp
