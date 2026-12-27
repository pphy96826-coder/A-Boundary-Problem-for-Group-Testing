import Budget.WidthSharp

/-!
# An exact formula for short private rows

With no separate test-count budgets, the positive child of a core query
can identify at most 2^h indices using h further tests. This gives a
sharp cumulative bound even when the number of private items is small.
-/

namespace HHW.Budget.WidthSharp

open Lower (Touch)

variable {s a i j w b z h : Nat} {P : List Nat → Prop} {I J q X Y : List Nat}

/-- The number of core indices distinguishable in h queries besides
a distinguished candidate which answers all core queries negatively. -/
def slots (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => slots w k + min w (2^k)

/-- Occupancy of a list of private candidates. -/
def reserve (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => slots w k + 1

private theorem slots_bounds (w h : Nat) :
    min w (2^h) ≤ slots w h + 1 ∧ slots w h + 1 ≤ 2^h := by
  induction h with
  | zero => simp [slots,Nat.min_le_right]
  | succ k ih =>
    rw [slots,Nat.pow_succ]
    omega

private theorem reserve_le (le : i ≤ h+1) : reserve w i ≤ slots w h + 1 := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [reserve]
    apply Nat.add_le_add_right
    have kh : k ≤ h := by omega
    clear le
    induction kh with
    | refl => exact Nat.le_refl _
    | step up ih =>
      apply Nat.le_trans ih
      rw [slots]
      exact Nat.le_add_right ..

private theorem step_cost (hw : 1 ≤ w) (h : Nat) : 1 ≤ min w (2^h) :=
  Nat.le_min.mpr ⟨hw,Nat.pow_pos (by decide)⟩

private theorem erase_cost (hw : 1 ≤ w) (small : (I.erase i).length ≤ h+1) :
    I.length ≤ h+2 ∧ reserve w I.length ≤ reserve w (I.erase i).length + min w (2^h) := by
  by_cases m : i ∈ I
  · have step : I.length = (I.erase i).length + 1 := by
      rw [List.length_erase_of_mem m]
      have := List.length_pos_of_mem m
      omega
    refine ⟨by omega,?_⟩
    rw [step]
    cases e : (I.erase i).length with
    | zero => simpa only [reserve,slots,Nat.zero_add] using step_cost hw h
    | succ k =>
      have p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ h)
      rw [reserve,reserve,slots]
      omega
  · rw [List.erase_of_not_mem m] at small ⊢
    exact ⟨by omega,Nat.le_add_right ..⟩

private theorem leaf_candidates (ni : I.Nodup) (nj : J.Nodup)
    (stars : ∀ i ∈ I, i < a ∧ P (badA s a i))
    (extras : ∀ j ∈ J, j < s ∧ P (badB s a j))
    (one : ∀ X Y, P X → P Y → X.Perm Y) : I.length+J.length ≤ 1 := by
  cases I with
  | nil =>
    cases J with
    | nil => decide
    | cons j ys =>
      have sub : j :: ys ⊆ [j] := by
        intro k mk
        obtain ⟨lt,pj⟩ := extras j List.mem_cons_self
        obtain ⟨hk,pk⟩ := extras k mk
        have m := (one _ _ pj pk).subset ((mem_badB lt).mpr (.inl rfl))
        have := (mem_badB hk).mp m
        exact List.mem_singleton.mpr (by omega)
      rw [List.length_nil,Nat.zero_add]
      exact nj.length_le_of_subset sub
  | cons i xs =>
    obtain ⟨hi,pi⟩ := stars i List.mem_cons_self
    cases J with
    | nil =>
      have sub : i :: xs ⊆ [i] := by
        intro k mk
        obtain ⟨_,pk⟩ := stars k mk
        apply List.mem_singleton.mpr
        apply Classical.byContradiction
        intro ne
        have m : s+i ∈ badA s a k := mem_badA.mpr (by omega)
        exact (mem_badA.mp ((one _ _ pk pi).subset m)).2.2 rfl
      exact ni.length_le_of_subset sub
    | cons j ys =>
      obtain ⟨lt,pj⟩ := extras j List.mem_cons_self
      have m := (one _ _ pj pi).subset ((mem_badB lt).mpr (.inl rfl))
      have := (mem_badA.mp m).1
      omega

/-- Either a core query sends at most min(w,2^h) indices to a positive
child, or an external query loses at most one candidate on the other path. -/
private theorem capacity_lower (hw : 1 ≤ w) (t : JointTree w b z h P)
    (ni : I.Nodup) (nj : J.Nodup)
    (stars : ∀ i ∈ I, i < a ∧ P (badA s a i))
    (extras : ∀ j ∈ J, j < s ∧ P (badB s a j)) :
    I.length ≤ h+1 ∧ reserve w I.length+J.length ≤ slots w h+1 := by
  induction t generalizing I J with
  | leaf one =>
    have few := leaf_candidates ni nj stars extras one
    have one : reserve w I.length = I.length := by
      rcases (by omega : I.length = 0 ∨ I.length = 1) with eq|eq <;> rw [eq] <;> rfl
    omega
  | @ask b z c r h P q width _ _ _ _ _ no yes =>
    rw [slots]
    by_cases outside : ∃ x ∈ q, s ≤ x ∧ x < 3*s+a
    · obtain ⟨x,xq,xlo,xhi⟩ := outside
      by_cases privateItem : x < s+a
      · have sub := yes (ni.erase (x-s)) nj (by
          intro i m
          obtain ⟨ne,mi⟩ := ni.mem_erase_iff.mp m
          obtain ⟨lt,hp⟩ := stars i mi
          exact ⟨lt,hp,x,mem_badA.mpr (by omega),xq⟩) (by
          intro j m
          obtain ⟨lt,hp⟩ := extras j m
          exact ⟨lt,hp,x,(mem_badB lt).mpr (by omega),xq⟩)
        have loss := erase_cost hw sub.1
        omega
      · let y := if x < 2*s+a then x-(s+a) else x-(2*s+a)
        have sub := yes ni (nj.erase y) (by
          intro i m
          obtain ⟨lt,hp⟩ := stars i m
          exact ⟨lt,hp,x,mem_badA.mpr (by omega),xq⟩) (by
          intro j m
          obtain ⟨ne,mj⟩ := nj.mem_erase_iff.mp m
          obtain ⟨lt,hp⟩ := extras j mj
          refine ⟨lt,hp,x,(mem_badB lt).mpr ?_,xq⟩
          unfold y at ne
          split at ne <;> omega)
        have loss : J.length ≤ (J.erase y).length + 1 := by
          by_cases m : y ∈ J
          · rw [List.length_erase_of_mem m]
            omega
          · rw [List.erase_of_not_mem m]
            omega
        have := step_cost hw h
        omega
    · let f := fun j => decide (j ∈ q)
      have neg := no (J := J.filter (fun j => !f j)) ni
        (nj.sublist (List.filter_sublist ..)) (by
        intro i m
        obtain ⟨lt,hp⟩ := stars i m
        refine ⟨lt,hp,?_⟩
        rintro ⟨x,mem,xq⟩
        obtain ⟨xlo,xhi,_⟩ := mem_badA.mp mem
        exact outside ⟨x,xq,xlo,xhi⟩) (by
        intro j m
        obtain ⟨mj,out⟩ := List.mem_filter.mp m
        have ne : j ∉ q := by simpa [f] using out
        obtain ⟨lt,hp⟩ := extras j mj
        refine ⟨lt,hp,?_⟩
        rintro ⟨x,mem,xq⟩
        rcases (mem_badB lt).mp mem with rfl | ⟨xlo,xhi,_⟩
        · exact ne xq
        · exact outside ⟨x,xq,xlo,xhi⟩)
      have nd : (J.filter f).Nodup := nj.sublist (List.filter_sublist ..)
      have pos := yes (I := []) (by simp) nd (by simp) (by
        intro j m
        obtain ⟨mj,inside⟩ := List.mem_filter.mp m
        obtain ⟨lt,hp⟩ := extras j mj
        exact ⟨lt,hp,j,(mem_badB lt).mpr (.inl rfl),of_decide_eq_true inside⟩)
      have power := (slots_bounds w h).2
      have sub : J.filter f ⊆ q := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
      have len := nd.length_le_of_subset sub
      have count := (List.filter_append_perm f J).length_eq
      rw [List.length_append] at count
      omega

private theorem locate (hw : 1 ≤ w) (D : List Nat)
    (size : D.length ≤ h+1) (sub : D ⊆ List.range a)
    (all : ∀ X, P X → ∃ i ∈ D, X.Perm (badA s a i)) : JointTree w b z h P := by
  induction D generalizing h P with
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
      cases h with
      | zero => simp at size
      | succ h =>
        have hi := List.mem_range.mp (sub List.mem_cons_self)
        refine JointTree.ask [s+i] hw (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
        · have forced : ∀ X, P X ∧ ¬ Touch [s+i] X → X.Perm (badA s a i) := by
            rintro X ⟨hx,miss⟩
            obtain ⟨k,_,pk⟩ := all X hx
            have eq : k = i := by
              apply Classical.byContradiction
              intro ne
              exact miss ⟨s+i,pk.symm.subset (mem_badA.mpr (by omega)),List.mem_cons_self⟩
            exact eq ▸ pk
          exact .leaf (fun X Y hx hy => (forced X hx).trans (forced Y hy).symm)
        · rw [List.length_cons] at size
          apply ih (by omega) (fun _ m => sub (.tail _ m))
          rintro X ⟨hx,l,lx,lq⟩
          obtain ⟨k,mk,pk⟩ := all X hx
          have ne := (mem_badA.mp (pk.subset lx)).2.2
          rw [List.mem_singleton] at lq
          exact ⟨k,(List.mem_cons.mp mk).resolve_left (by omega),pk⟩

/-- A positive core query leaves a single unknown index. The same scan
works recursively, since min(w,2^h) indices fit in a depth-h subtree. -/
private theorem capacity_upper (hw : 1 ≤ w)
    (si : I ⊆ List.range a) (sj : J ⊆ List.range s)
    (small : I.length ≤ h+1)
    (bound : reserve w I.length + J.length ≤ slots w h+1)
    (active : ∀ X, P X →
      (∃ i ∈ I, X.Perm (badA s a i)) ∨ (∃ j ∈ J, X.Perm (badB s a j))) :
    JointTree w h h h P := by
  induction h generalizing P I J with
  | zero =>
    have eq : reserve w I.length = I.length := by
      rcases (by omega : I.length = 0 ∨ I.length = 1) with eq|eq <;> rw [eq] <;> rfl
    rw [eq,slots] at bound
    apply JointTree.leaf
    intro X Y hx hy
    rcases active X hx with ⟨i,mi,p⟩ | ⟨i,mi,p⟩ <;>
      rcases active Y hy with ⟨j,mj,r⟩ | ⟨j,mj,r⟩
    · have l : I.length = 1 := by have := List.length_pos_of_mem mi; omega
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp l
      rw [List.mem_singleton] at mi mj
      subst i j
      exact p.trans r.symm
    · have := List.length_pos_of_mem mi
      have := List.length_pos_of_mem mj
      omega
    · have := List.length_pos_of_mem mi
      have := List.length_pos_of_mem mj
      omega
    · have l : J.length = 1 := by have := List.length_pos_of_mem mi; omega
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp l
      rw [List.mem_singleton] at mi mj
      subst i j
      exact p.trans r.symm
  | succ h ih =>
    by_cases none : J = []
    · refine locate (s := s) hw I small si ?_
      intro X hx
      exact (active X hx).resolve_right (by simp [none])
    have few : I.length ≤ h+1 := by
      have pos : 0 < J.length := List.length_pos_iff.mpr none
      by_cases many : I.length = h+2
      · rw [many,reserve] at bound
        omega
      · omega
    have room := reserve_le (w := w) few
    let k := min w (2^h)
    have inside := (List.take_subset k J).trans sj
    have len := List.length_take_le k J
    refine JointTree.ask (J.take k) (Nat.le_trans len (Nat.min_le_left ..)) (c := h) (r := h)
      (by omega) (by omega) (.inr ⟨by omega,by omega⟩) ?_ ?_
    · refine JointTree.expand (ih si ((List.drop_subset k J).trans sj) few ?_ ?_)
        (Nat.le_refl _) (Nat.le_succ _) (Nat.le_refl _)
      · rw [slots] at bound
        rw [List.length_drop]
        unfold k
        omega
      · rintro X ⟨hx,miss⟩
        rcases active X hx with left | ⟨j,mj,perm⟩
        · exact .inl left
        have lt := List.mem_range.mp (sj mj)
        have out : j ∉ J.take k := fun m =>
          miss ⟨j,perm.symm.subset ((mem_badB lt).mpr (.inl rfl)),m⟩
        rw [← List.take_append_drop k J] at mj
        exact .inr ⟨j,(List.mem_append.mp mj).resolve_left out,perm⟩
    · refine ih (I := []) (by simp) inside (by simp) ?_ ?_
      · rw [List.length_nil,reserve,Nat.zero_add]
        exact Nat.le_trans len (slots_bounds w h).1
      · rintro X ⟨hx,x,m,xq⟩
        have lt := List.mem_range.mp (inside xq)
        rcases active X hx with ⟨i,_,p⟩ | ⟨j,mj,p⟩
        · have := (mem_badA.mp (p.subset m)).1
          omega
        · have := (mem_badB (List.mem_range.mp (sj mj))).mp (p.subset m)
          have eq : x = j := by omega
          exact .inr ⟨j,eq ▸ xq,p⟩

/-- All private-row lengths including zero, with no charge restrictions. -/
theorem capacity_iff (hw : 1 ≤ w) (hs : 2 ≤ s) :
    (∃ b z, JointTree w b z h (family s a)) ↔
      a ≤ h+1 ∧ reserve w a+s ≤ slots w h+1 := by
  constructor
  · rintro ⟨b,z,t⟩
    have le := capacity_lower hw t (List.nodup_range (n := a)) (List.nodup_range (n := s))
      (fun _ m => ⟨List.mem_range.mp m,validA (List.mem_range.mp m)⟩)
      (fun _ m => ⟨List.mem_range.mp m,validB (List.mem_range.mp m)⟩)
    simpa only [List.length_range] using le
  · rintro ⟨small,bound⟩
    refine ⟨h,h,capacity_upper hw (List.Subset.refl (List.range a)) (List.Subset.refl (List.range s))
      (by rwa [List.length_range]) (by rwa [List.length_range,List.length_range]) ?_⟩
    intro X hx
    simpa only [List.mem_range] using classify hx hs

/-- For nonempty private rows this reads
s ≤ ∑ (a−1 ≤ i < h), min(w,2^i). -/
theorem short_iff (hw : 1 ≤ w) (hs : 2 ≤ s) (ha : 1 ≤ a) :
    (∃ b z, JointTree w b z h (family s a)) ↔ slots w (a-1)+s ≤ slots w h := by
  rw [capacity_iff hw hs]
  have eq : reserve w a = slots w (a-1)+1 := by
    cases a with
    | zero => omega
    | succ a => rfl
  rw [eq]
  constructor
  · omega
  · intro bound
    by_cases enough : a ≤ h+1
    · omega
    · have le := reserve_le (w := w) (by omega : h+1 ≤ a-1+1)
      rw [reserve] at le
      omega

/-- A height equal to the private row length is possible precisely
when both query width and binary information capacity suffice. -/
theorem at_private_iff (hw : 1 ≤ w) (hs : 2 ≤ s) (ha : 1 ≤ a) :
    (∃ b z, JointTree w b z a (family s a)) ↔ s ≤ w ∧ s ≤ 2^(a-1) := by
  rw [short_iff hw hs ha]
  cases a with
  | zero => omega
  | succ a =>
    rw [Nat.succ_sub_one,slots]
    omega

/-- The minimum extra test forced by lowering width from g−1 to g−2
already occurs for a private row of length 1+ceil(log₂ s). -/
theorem short_sharp (hs : 2 ≤ s) (ha : 1 ≤ a) (binary : s ≤ 2^(a-1)) :
    (∃ b z, JointTree s b z a (family s a)) ∧
    (∃ b z, JointTree (s-1) b z (a+1) (family s a)) ∧
    (∀ w b z h, JointTree w b z h (family s a) → a ≤ h) ∧
    (∀ w b z h, w < s → JointTree w b z h (family s a) → a+1 ≤ h) := by
  have base : ∀ w b z h, JointTree w b z h (family s a) → a ≤ h := by
    intro w b z h t
    have le := (short_iff (w := w+1) (by omega) hs ha).mp
      ⟨b,z,t.expand (Nat.le_refl _) (Nat.le_refl _) (by omega)⟩
    by_cases ok : a ≤ h
    · exact ok
    · have rev := reserve_le (w := w+1) (by omega : h+1 ≤ a-1+1)
      rw [reserve] at rev
      omega
  refine ⟨(at_private_iff (by omega) hs ha).mpr ⟨Nat.le_refl _,binary⟩,?_,base,?_⟩
  · rw [short_iff (by omega) hs ha]
    cases a with
    | zero => omega
    | succ a =>
      rw [Nat.succ_sub_one] at binary ⊢
      rw [slots,slots,Nat.pow_succ]
      omega
  · intro w b z h small t
    have le := base w b z h t
    by_cases eq : h = a
    · subst h
      have bad := (at_private_iff (w := s-1) (by omega) hs ha).mp
        ⟨b,z,t.expand (Nat.le_refl _) (Nat.le_refl _) (by omega)⟩
      omega
    · omega

#print axioms capacity_iff
#print axioms short_iff
#print axioms at_private_iff
#print axioms short_sharp

end HHW.Budget.WidthSharp
