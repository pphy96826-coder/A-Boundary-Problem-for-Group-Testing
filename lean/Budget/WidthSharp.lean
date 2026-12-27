import Budget.WidthSharpLower

/-!
# Exact height under arbitrary width and large-test restrictions

Scan the core Q in blocks. The first positive answer leaves only the
B family, while an entirely negative scan leaves only the A family.
The remaining index can be found by singleton queries. The resulting
height matches both weighted lower bounds.
-/

namespace HHW.Budget.WidthSharp

open Lower (Touch Valid)

variable {s a i j w b z h t : Nat} {P : List Nat → Prop} {X Y q : List Nat}

private theorem equiv (p : X.Perm Y) : Touch q X ↔ Touch q Y := by
  constructor
  · rintro ⟨i,m,iq⟩
    exact ⟨i,p.subset m,iq⟩
  · rintro ⟨i,m,iq⟩
    exact ⟨i,p.symm.subset m,iq⟩

private theorem unique_index {D : List Nat} (f : Nat → List Nat) (probe : Nat → Nat)
    (hw : 1 ≤ w) (sub : D ⊆ List.range t)
    (split : ∀ i j, i < t → j < t → (Touch [probe i] (f j) ↔ i ≠ j))
    (all : ∀ X, P X → ∃ i ∈ D, X.Perm (f i)) :
    JointTree w b z (D.length-1) P := by
  induction D generalizing P with
  | nil =>
    apply JointTree.leaf
    intro X _ hx _
    obtain ⟨_,mem,_⟩ := all X hx
    contradiction
  | cons i D ih =>
    cases D with
    | nil =>
      apply JointTree.leaf
      intro X Y hx hy
      obtain ⟨j,mj,p⟩ := all X hx
      obtain ⟨k,mk,r⟩ := all Y hy
      rw [List.mem_singleton] at mj mk
      subst j k
      exact p.trans r.symm
    | cons j D =>
      have hi := List.mem_range.mp (sub List.mem_cons_self)
      refine JointTree.ask [probe i] hw (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
      · have forced : ∀ X, P X ∧ ¬ Touch [probe i] X → X.Perm (f i) := by
          rintro X ⟨hx,miss⟩
          obtain ⟨k,mk,pk⟩ := all X hx
          have same : i = k := Classical.byContradiction fun ne =>
            miss ((equiv pk).mpr ((split i k hi (List.mem_range.mp (sub mk))).mpr ne))
          exact same.symm ▸ pk
        exact .leaf (fun X Y hx hy => (forced X hx).trans (forced Y hy).symm)
      · apply ih (fun _ m => sub (.tail _ m))
        rintro X ⟨hx,hit⟩
        obtain ⟨k,mk,pk⟩ := all X hx
        have ne := (split i k hi (List.mem_range.mp (sub mk))).mp ((equiv pk).mp hit)
        exact ⟨k,(List.mem_cons.mp mk).resolve_left (Ne.symm ne),pk⟩

private theorem onlyA (hw : 1 ≤ w) (hs : 2 ≤ s) :
    JointTree w b z (a-1) (fun X => family s a X ∧ ¬ Touch (List.range s) X) := by
  have t : JointTree w b z ((List.range a).length-1)
      (fun X => family s a X ∧ ¬ Touch (List.range s) X) := by
    apply unique_index (badA s a) (fun i => s+i) hw (List.Subset.refl _)
      (fun _ _ hi _ => probeA hi)
    rintro X ⟨hx,miss⟩
    rcases classify hx hs with ⟨i,hi,p⟩ | ⟨i,hi,p⟩
    · exact ⟨i,List.mem_range.mpr hi,p⟩
    · exact False.elim (miss ((equiv p).mpr (hitB hi)))
  simpa using t

private theorem onlyB (hw : 1 ≤ w) (hs : 2 ≤ s) :
    JointTree w b z (s-1) (fun X => family s a X ∧ Touch (List.range s) X) := by
  have t : JointTree w b z ((List.range s).length-1)
      (fun X => family s a X ∧ Touch (List.range s) X) := by
    apply unique_index (badB s a) (fun i => s+a+i) hw (List.Subset.refl _)
      (fun _ _ hi hj => probeB hi hj)
    rintro X ⟨hx,hit⟩
    rcases classify hx hs with ⟨i,_,p⟩ | ⟨i,hi,p⟩
    · exact False.elim (missA ((equiv p).mp hit))
    · exact ⟨i,List.mem_range.mpr hi,p⟩
  simpa using t

private theorem take_block (bound : fits w b z (t+1) s) :
    ∃ k c p, k ≤ w ∧ c ≤ b ∧ p ≤ z ∧ (k ≤ 2 ∨ c < b ∧ p < z) ∧
      fits w c z t (s-k) := by
  obtain ⟨total,paid⟩ := bound
  rw [Nat.mul_add,Nat.mul_one] at paid total
  by_cases none : b = 0 ∨ z = 0
  · have empty : allowance b z = 0 := by
      unfold allowance
      split <;> omega
    refine ⟨min w 2,b,z,Nat.min_le_left ..,Nat.le_refl _,Nat.le_refl _,
      .inl (Nat.min_le_right ..),?_⟩
    rw [empty,Nat.mul_zero] at paid
    unfold fits
    rw [empty,Nat.mul_zero]
    have := Nat.mul_le_mul_right t (Nat.min_le_left w 2)
    omega
  · refine ⟨w,b-1,z-1,Nat.le_refl _,by omega,by omega,.inr ⟨by omega,by omega⟩,?_⟩
    have cost : (w-min w 2)*b = (w-min w 2)*(b-1) + (w-min w 2) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ b)]
    unfold fits allowance at *
    rw [if_neg (by omega),cost] at paid
    rw [if_neg (by omega)]
    omega

private theorem scan (hw : 1 ≤ w) (hs : 2 ≤ s) (ha : s ≤ a)
    (sub : q ⊆ List.range s) (bound : fits w b z t q.length)
    (active : ∀ X, P X → family s a X ∧ (Touch (List.range s) X → Touch q X)) :
    JointTree w b z (a-1+t) P := by
  induction t generalizing b z P q with
  | zero =>
    have nil := bound.1
    rw [Nat.mul_zero,Nat.le_zero,List.length_eq_zero_iff] at nil
    subst q
    apply JointTree.mono (onlyA hw hs)
    intro X hx
    obtain ⟨ok,hit⟩ := active X hx
    exact ⟨ok,fun m => by obtain ⟨_,_,no⟩ := hit m; contradiction⟩
  | succ t ih =>
    obtain ⟨k,c,p,width,cost,pos,small,rest⟩ := take_block bound
    have len := List.length_take_le k q
    refine JointTree.ask (q.take k) (Nat.le_trans len width) cost pos
      (small.imp_left (Nat.le_trans len ·)) ?_ ?_
    · apply ih (sub := (List.drop_subset _ _).trans sub) (by rw [List.length_drop]; exact rest)
      rintro X ⟨hx,miss⟩
      obtain ⟨ok,hit⟩ := active X hx
      refine ⟨ok,?_⟩
      intro old
      obtain ⟨i,m,iq⟩ := hit old
      rw [← List.take_append_drop k q] at iq
      exact ⟨i,m,(List.mem_append.mp iq).resolve_left (fun h => miss ⟨i,m,h⟩)⟩
    · apply JointTree.mono (JointTree.lift (onlyB hw hs) (by omega : s-1 ≤ a-1+t))
      rintro X ⟨hx,i,m,iq⟩
      exact ⟨(active X hx).1,i,m,sub (List.take_subset _ _ iq)⟩

theorem upper (hw : 1 ≤ w) (hs : 2 ≤ s) (ha : s ≤ a) (bound : fits w b z t s) :
    JointTree w b z (a-1+t) (family s a) :=
  scan hw hs ha (List.Subset.refl _) (by rwa [List.length_range]) (fun _ hx => ⟨hx,id⟩)

theorem fits_iff :
    fits w b z t s ↔ s ≤ min w 2*t + (w-min w 2)*min (allowance b z) t := by
  have split : w*t = min w 2*t + (w-min w 2)*t := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.min_le_left w 2)]
  unfold fits
  rw [split]
  by_cases le : allowance b z ≤ t
  · rw [Nat.min_eq_left le]
    have := Nat.mul_le_mul_left (w-min w 2) le
    omega
  · rw [Nat.min_eq_right (by omega : t ≤ allowance b z)]
    have := Nat.mul_le_mul_left (w-min w 2) (by omega : t ≤ allowance b z)
    omega

/-- Exact criterion for every width and both budgets. -/
theorem exact_iff (hw : 1 ≤ w) (hs : 2 ≤ s) (ha : s ≤ a) :
    JointTree w b z h (family s a) ↔
      s ≤ min w 2*(h+1-a) + (w-min w 2)*min (allowance b z) (h+1-a) := by
  rw [← fits_iff]
  constructor
  · exact lower hw
  · intro ok
    have enough : a ≤ h+1 := by
      by_cases lt : h+1 < a
      · have imp := ok.1
        rw [Nat.sub_eq_zero_of_le (by omega : h+1 ≤ a),Nat.mul_zero] at imp
        omega
      · omega
    exact (upper hw hs ha ok).lift (by omega)

/-- With no charge restrictions the optimum is a−1 + ceil(s/w). -/
theorem width_iff (hw : 1 ≤ w) (hs : 2 ≤ s) (ha : s ≤ a) :
    (∃ b z, JointTree w b z h (family s a)) ↔ a-1+(s+w-1)/w ≤ h := by
  have div : (s+w-1)/w ≤ h+1-a ↔ s ≤ w*(h+1-a) := by
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hw,Nat.succ_mul,Nat.mul_comm (h+1-a)]
    omega
  constructor
  · rintro ⟨b,z,t⟩
    have le := (lower hw t).1
    have pos : a ≤ h+1 := by
      by_cases bad : h+1 < a
      · rw [Nat.sub_eq_zero_of_le (by omega : h+1 ≤ a),Nat.mul_zero] at le
        omega
      · omega
    have := div.mpr le
    omega
  · intro ok
    refine ⟨h+1-a,1,(exact_iff hw hs ha).mpr ?_⟩
    rw [show allowance (h+1-a) 1 = h+1-a by rfl,Nat.min_self,
      ← Nat.add_mul,Nat.add_sub_of_le (Nat.min_le_left w 2)]
    exact div.mp (by omega)

/-- Loss of one query when the cap drops from g−1 to g−2, with g=s+1.
Both constructions have at most one large test on a path. -/
theorem sharp (hs : 2 ≤ s) (ha : s ≤ a) :
    (history s a).Nodup ∧
    (∀ q ∈ history s a, ∃ i j, i < j ∧ j < 3*s+a ∧ q = [i,j]) ∧
    JointTree s 1 1 a (family s a) ∧
    (∀ w b z h, JointTree w b z h (family s a) → a ≤ h) ∧
    JointTree (s-1) 1 1 (a+1) (family s a) ∧
    (∀ w b z h, w < s → JointTree w b z h (family s a) → a+1 ≤ h) := by
  obtain ⟨nd,pairs⟩ := history_pairs s a
  refine ⟨nd,pairs,?_,?_,?_,?_⟩
  · apply (exact_iff (by omega) hs ha).mpr
    rw [show a+1-a = 1 by omega, show allowance 1 1 = 1 by rfl,Nat.min_self,
      Nat.mul_one,Nat.mul_one,Nat.add_sub_of_le (Nat.min_le_left s 2)]
    exact Nat.le_refl _
  · intro w b z h t
    have le := (lower (by omega : 1 ≤ w+1)
      (t.expand (Nat.le_refl _) (Nat.le_refl _) (by omega))).1
    by_cases bad : h < a
    · rw [Nat.sub_eq_zero_of_le (by omega : h+1 ≤ a),Nat.mul_zero] at le
      omega
    · omega
  · apply (exact_iff (by omega) hs ha).mpr
    rw [show a+1+1-a = 2 by omega,show allowance 1 1 = 1 by rfl,
      Nat.min_eq_left (by decide : 1 ≤ 2), Nat.mul_two, Nat.mul_one]
    omega
  · intro w b z h lt t
    have le := (lower (by omega : 1 ≤ s-1)
      (t.expand (Nat.le_refl _) (Nat.le_refl _) (by omega))).1
    by_cases bad : h ≤ a
    · have few := Nat.mul_le_mul_left (s-1) (by omega : h+1-a ≤ 1)
      rw [Nat.mul_one] at few
      omega
    · omega

#print axioms classify
#print axioms exact_iff
#print axioms width_iff
#print axioms sharp

end HHW.Budget.WidthSharp
