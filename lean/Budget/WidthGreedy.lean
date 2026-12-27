import Budget.WidthShortGap

/-!
# Greedy search with a width bound and two pathwise budgets

Here the private row may have any length. At each core test we take the
largest block whose positive child fits the remaining resources. The
following recurrence is exact even when the size of a positive child
limits the usable pool width.
-/

namespace HHW.Budget.WidthSharp.Greedy

open Lower (Touch)

variable {s a w h b z c r i j : Nat} {P : List Nat → Prop} {I J X Y : List Nat}

/-- Maximum permitted size of the next query. -/
def limit (w b z : Nat) := if b = 0 ∨ z = 0 then min w 2 else w

/-- Capacity for B alone. The two recursive calls correspond to a
negative and a positive answer, respectively. -/
def pure (w : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | h+1, b, z =>
    pure w h (b-1) z + min (limit w b z) (pure w h (b-1) (z-1))

/-- Maximum useful size of a first positive block. -/
def block (w h b z : Nat) := min (limit w b z) (pure w h (b-1) (z-1))

/-- Lower bound on the size available even without charges. -/
def basic (w h : Nat) := min (min w 2) (h+1)

/-- Capacity for B when k private candidates have to be retained. -/
def capacity (w k : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => if k = 0 then 1 else 0
  | h+1, b, z => capacity w k h (b-1) z + if k ≤ h+1 then block w h b z else 0

theorem zero_private (w h b z : Nat) : capacity w 0 h b z = pure w h b z := by
  induction h generalizing b z with
  | zero => rfl
  | succ h ih => simp only [capacity,ih,block,pure,Nat.zero_le,if_true]

theorem full_private (le : h+1 ≤ i) : capacity w i h b z = 0 := by
  induction h generalizing b z with
  | zero => rw [capacity,if_neg (by omega)]
  | succ h ih => rw [capacity,if_neg (by omega),ih (by omega)]

theorem limit_mono (bc : b ≤ c) (zr : z ≤ r) : limit w b z ≤ limit w c r := by
  unfold limit
  split <;> split <;> omega

theorem pure_mono (bc : b ≤ c) (zr : z ≤ r) : pure w h b z ≤ pure w h c r := by
  induction h generalizing b z c r with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    rw [pure,pure]
    have x := ih (Nat.sub_le_sub_right bc 1) zr
    have y := ih (Nat.sub_le_sub_right bc 1) (Nat.sub_le_sub_right zr 1)
    have := limit_mono (w := w) bc zr
    omega

theorem pure_strict (hw : 1 ≤ w) : pure w h b z < pure w (h+1) b z := by
  induction h generalizing b z with
  | zero =>
    simp only [pure,limit]
    split <;> omega
  | succ h ih =>
    have x := ih (b := b-1) (z := z)
    have y := ih (b := b-1) (z := z-1)
    have step : pure w (h+1) b z = pure w h (b-1) z + block w h b z := rfl
    rw [step,pure]
    unfold block
    omega

theorem pure_min (hw : 1 ≤ w) : h+1 ≤ pure w h b z := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih => exact Nat.lt_of_le_of_lt ih (pure_strict hw)

theorem basic_pos (hw : 1 ≤ w) : 1 ≤ basic w h := by
  unfold basic
  omega

theorem block_min (hw : 1 ≤ w) : basic w h ≤ block w h b z := by
  have := pure_min (h := h) (b := b-1) (z := z-1) hw
  unfold basic block limit
  split <;> omega

theorem block_mono (bc : b ≤ c) (zr : z ≤ r) : block w h b z ≤ block w h c r := by
  have x := pure_mono (w := w) (h := h) (Nat.sub_le_sub_right bc 1) (Nat.sub_le_sub_right zr 1)
  have y := limit_mono (w := w) bc zr
  unfold block
  omega

theorem block_step (hw : 1 ≤ w) : block w h b z ≤ block w (h+1) b z := by
  have := pure_strict (h := h) (b := b-1) (z := z-1) hw
  unfold block
  omega

/-- The advantage of a large first block cannot decrease when the
remaining height increases. -/
theorem advantage (hw : 1 ≤ w) :
    block w h b z + basic w (h+1) ≤ block w (h+1) b z + basic w h := by
  cases h with
  | zero =>
    have := block_min (h := 0+1) (b := b) (z := z) hw
    have eq : block w 0 b z = basic w 0 := by
      unfold block basic limit
      rw [pure]
      split <;> omega
    omega
  | succ h =>
    have := block_step (h := h+1) (b := b) (z := z) hw
    unfold basic
    omega

theorem mono (bc : b ≤ c) (zr : z ≤ r) :
    capacity w i h b z ≤ capacity w i h c r := by
  induction h generalizing b z c r with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    rw [capacity,capacity]
    have x := ih (Nat.sub_le_sub_right bc 1) zr
    have := block_mono (w := w) (h := h) bc zr
    split <;> omega

/-- Delaying a singleton private probe cannot hurt. -/
theorem shift (hw : 1 ≤ w) :
    capacity w i h b z ≤ capacity w (i+1) (h+1) b z := by
  induction h generalizing b z with
  | zero =>
    have := Nat.le_trans (basic_pos (h := 0) hw) (block_min (b := b) (z := z) hw)
    simp only [capacity]
    by_cases zero : i = 0
    · subst i
      simp at *
      omega
    · rw [if_neg zero]
      exact Nat.zero_le _
  | succ h ih =>
    have old := ih (b := b-1) (z := z)
    have better := block_step (h := h) (b := b) (z := z) hw
    have left : capacity w i (h+1) b z =
        capacity w i h (b-1) z + if i ≤ h+1 then block w h b z else 0 := rfl
    have right : capacity w (i+1) (h+1+1) b z =
        capacity w (i+1) (h+1) (b-1) z + if i+1 ≤ h+1+1 then block w (h+1) b z else 0 := rfl
    rw [left,right]
    split <;> split <;> omega

/-- Even an uncharged first block adds no more capacity than the
greedy choice with the same budgets. -/
theorem uncharged (hw : 1 ≤ w) (le : i ≤ h+1) :
    capacity w i h b z + basic w h ≤ capacity w i (h+1) b z := by
  induction h generalizing b z with
  | zero =>
    rw [capacity,capacity,capacity,if_pos le]
    have := block_min (h := 0) (b := b) (z := z) hw
    omega
  | succ h ih =>
    have right : capacity w i (h+1+1) b z =
        capacity w i (h+1) (b-1) z + block w (h+1) b z := by
      rw [capacity,if_pos le]
    rw [right]
    by_cases few : i ≤ h+1
    · have left : capacity w i (h+1) b z =
          capacity w i h (b-1) z + block w h b z := by
        rw [capacity,if_pos few]
      have prev := ih (b := b-1) (z := z) few
      have := advantage (h := h) (b := b) (z := z) hw
      omega
    · have zero := full_private (w := w) (h := h+1) (b := b) (z := z) (i := i) (by omega)
      have := block_min (h := h+1) (b := b) (z := z) hw
      omega

/-- No legal first block beats the greedy split. -/
theorem first (hw : 1 ≤ w) (le : i ≤ h+1) (cost : c ≤ b)
    (width : j ≤ w) (legal : j ≤ 2 ∨ c < b ∧ r < z) (fit : j ≤ pure w h c r) :
    capacity w i h c z + j ≤ capacity w i (h+1) b z := by
  rcases legal with small | charged
  · have few : j ≤ basic w h := by
      unfold basic
      cases h with
      | zero =>
        rw [pure] at fit
        omega
      | succ h => omega
    have left := mono (i := i) (h := h) (w := w) cost (Nat.le_refl z)
    have := uncharged (b := b) (z := z) hw le
    omega
  · have x := mono (i := i) (h := h) (w := w) (by omega : c ≤ b-1) (Nat.le_refl z)
    have y := pure_mono (h := h) (w := w) (by omega : c ≤ b-1) (by omega : r ≤ z-1)
    have rgt : capacity w i (h+1) b z =
        capacity w i h (b-1) z + min w (pure w h (b-1) (z-1)) := by
      rw [capacity,if_pos le,block,limit,if_neg (by omega)]
    omega

private theorem private_step (hw : 1 ≤ w) (cost : c ≤ b) (pos : r ≤ z)
    (le : (I.erase i).length ≤ h+1) :
    I.length ≤ h+2 ∧ capacity w (I.erase i).length h c r ≤ capacity w I.length (h+1) b z := by
  have relax := mono (i := (I.erase i).length) (h := h) (w := w) cost pos
  by_cases m : i ∈ I
  · have step : I.length = (I.erase i).length + 1 := by
      rw [List.length_erase_of_mem m]
      have := List.length_pos_of_mem m
      omega
    refine ⟨by omega,?_⟩
    rw [step]
    exact Nat.le_trans relax (shift hw)
  · have next := uncharged (b := b) (z := z) hw le
    rw [List.erase_of_not_mem m] at le relax next ⊢
    omega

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

theorem lower (hw : 1 ≤ w) (t : JointTree w b z h P)
    (ni : I.Nodup) (nj : J.Nodup)
    (stars : ∀ i ∈ I, i < a ∧ P (badA s a i))
    (extras : ∀ j ∈ J, j < s ∧ P (badB s a j)) :
    I.length ≤ h+1 ∧ J.length ≤ capacity w I.length h b z := by
  induction t generalizing I J with
  | @leaf b z h P one =>
    have few := leaf_candidates ni nj stars extras one
    have old : (if I.length = 0 then 1 else 0) ≤ capacity w I.length h b z := by
      by_cases zero : I.length = 0
      · rw [if_pos zero,zero,zero_private]
        have := pure_min (h := h) (b := b) (z := z) hw
        omega
      · rw [if_neg zero]
        exact Nat.zero_le _
    split at old <;> omega
  | @ask b z c r h P q width cost pos legal _ _ no yes =>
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
        have loss := private_step hw cost pos sub.1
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
        have next := uncharged (b := b) (z := z) hw sub.1
        have relax := mono (w := w) (h := h) (i := I.length) cost pos
        have := basic_pos (h := h) hw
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
      have right := yes (I := []) (by simp) nd (by simp) (by
        intro j m
        obtain ⟨mj,inside⟩ := List.mem_filter.mp m
        obtain ⟨lt,hp⟩ := extras j mj
        exact ⟨lt,hp,j,(mem_badB lt).mpr (.inl rfl),of_decide_eq_true inside⟩)
      have fit := right.2
      rw [List.length_nil,zero_private] at fit
      have sub : J.filter f ⊆ q := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
      have len := nd.length_le_of_subset sub
      have count := (List.filter_append_perm f J).length_eq
      rw [List.length_append] at count
      have := first hw neg.1 cost (Nat.le_trans len width)
        (legal.imp_left (Nat.le_trans len ·)) fit
      omega

theorem upper (hw : 1 ≤ w)
    (si : I ⊆ List.range a) (sj : J ⊆ List.range s)
    (small : I.length ≤ h+1)
    (bound : J.length ≤ capacity w I.length h b z)
    (active : ∀ X, P X →
      (∃ i ∈ I, X.Perm (badA s a i)) ∨ (∃ j ∈ J, X.Perm (badB s a j))) :
    JointTree w b z h P := by
  induction h generalizing P I J b z with
  | zero =>
    rw [capacity] at bound
    have total : I.length + J.length ≤ 1 := by split at bound <;> omega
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
    · subst J
      cases I with
      | nil =>
        apply JointTree.leaf
        intro X _ hx _
        have := active X hx
        simp at this
      | cons i D =>
        have hi := List.mem_range.mp (si List.mem_cons_self)
        refine JointTree.ask [s+i] hw (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
        · have forced : ∀ X, P X ∧ ¬ Touch [s+i] X → X.Perm (badA s a i) := by
            rintro X ⟨hx,miss⟩
            obtain ⟨k,_,pk⟩ := (active X hx).resolve_right (by simp)
            have eq : k = i := by
              apply Classical.byContradiction
              intro ne
              exact miss ⟨s+i,pk.symm.subset (mem_badA.mpr (by omega)),List.mem_cons_self⟩
            exact eq ▸ pk
          exact .leaf (fun X Y hx hy => (forced X hx).trans (forced Y hy).symm)
        · rw [List.length_cons] at small
          apply ih (I := D) (fun _ m => si (.tail _ m)) sj (by omega) (Nat.zero_le _)
          rintro X ⟨hx,l,lx,lq⟩
          obtain ⟨k,mk,pk⟩ := (active X hx).resolve_right (by simp)
          have ne := (mem_badA.mp (pk.subset lx)).2.2
          rw [List.mem_singleton] at lq
          exact .inl ⟨k,(List.mem_cons.mp mk).resolve_left (by omega),pk⟩
    have few : I.length ≤ h+1 := by
      have pos : 0 < J.length := List.length_pos_iff.mpr none
      by_cases many : I.length = h+2
      · rw [full_private (by omega : h+1+1 ≤ I.length)] at bound
        omega
      · omega
    let k := block w h b z
    have kw : k ≤ w := by
      unfold k block limit
      split <;> omega
    have legal : k ≤ 2 ∨ b-1 < b ∧ z-1 < z := by
      unfold k block limit
      split <;> omega
    have inside := (List.take_subset k J).trans sj
    have len := List.length_take_le k J
    refine JointTree.ask (J.take k) (Nat.le_trans len kw) (c := b-1) (r := z-1)
      (Nat.sub_le ..) (Nat.sub_le ..) (legal.imp_left (Nat.le_trans len ·)) ?_ ?_
    · refine ih si ((List.drop_subset k J).trans sj) few ?_ ?_
      · rw [capacity,if_pos few] at bound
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
      · rw [List.length_nil,zero_private]
        exact Nat.le_trans len (Nat.min_le_right ..)
      · rintro X ⟨hx,x,m,xq⟩
        have lt := List.mem_range.mp (inside xq)
        rcases active X hx with ⟨i,_,p⟩ | ⟨j,mj,p⟩
        · have := (mem_badA.mp (p.subset m)).1
          omega
        · have := (mem_badB (List.mem_range.mp (sj mj))).mp (p.subset m)
          have eq : x = j := by omega
          exact .inr ⟨j,eq ▸ xq,p⟩

/-- Arbitrary private count, width, total budget, positive budget and height. -/
theorem exact_iff (hw : 1 ≤ w) (hs : 2 ≤ s) :
    JointTree w b z h (family s a) ↔ a ≤ h+1 ∧ s ≤ capacity w a h b z := by
  constructor
  · intro t
    have le := lower hw t (List.nodup_range (n := a)) (List.nodup_range (n := s))
      (fun _ m => ⟨List.mem_range.mp m,validA (List.mem_range.mp m)⟩)
      (fun _ m => ⟨List.mem_range.mp m,validB (List.mem_range.mp m)⟩)
    simpa only [List.length_range] using le
  · rintro ⟨small,bound⟩
    refine upper hw (List.Subset.refl (List.range a)) (List.Subset.refl (List.range s))
      (by rwa [List.length_range]) (by rwa [List.length_range,List.length_range]) ?_
    intro X hx
    simpa only [List.mem_range] using classify hx hs


variable {v : Nat}

private theorem clip_sum {x y p q : Nat} (hx : min v x ≤ p) (hy : min v y ≤ q) :
    min v (x+y) ≤ p+q := by omega

private theorem clip_min {x y p q : Nat} (hx : min v x ≤ p) (hy : min v y ≤ q) :
    min v (min x y) ≤ min p q := by omega

theorem limit_clip : min v (limit w b z) ≤ limit v b z := by
  unfold limit
  split <;> omega

theorem pure_clip : min v (pure w h b z) ≤ pure v h b z := by
  induction h generalizing b z with
  | zero => exact Nat.min_le_right ..
  | succ h ih =>
    rw [pure,pure]
    exact clip_sum ih (clip_min limit_clip ih)

theorem block_clip : min v (block w h b z) ≤ block v h b z :=
  clip_min limit_clip pure_clip

theorem clip : min v (capacity w i h b z) ≤ capacity v i h b z := by
  induction h generalizing b z with
  | zero => exact Nat.min_le_right ..
  | succ h ih =>
    rw [capacity,capacity]
    apply clip_sum ih
    split
    · exact block_clip
    · exact Nat.min_le_right ..

theorem capacity_pos (hw : 1 ≤ w) (le : i ≤ h) : 1 ≤ capacity w i h b z := by
  cases h with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ h =>
    rw [capacity,if_pos le]
    have := Nat.le_trans (basic_pos (h := h) hw) (block_min (b := b) (z := z) hw)
    omega

/-- With room for two nonempty components, the loss of one unit of
width cannot lower capacity below the former width. -/
theorem clip_extra (hv : 1 ≤ v) (tall : i < h) :
    min (v+1) (capacity w i h b z) ≤ capacity v i h b z := by
  cases h with
  | zero => omega
  | succ h =>
    have left := clip (w := w) (i := i) (v := v) (h := h) (b := b-1) (z := z)
    have right := block_clip (w := w) (v := v) (h := h) (b := b) (z := z)
    have pos := capacity_pos (b := b-1) (z := z) hv (by omega : i ≤ h)
    have big := Nat.le_trans (basic_pos (h := h) hv) (block_min (b := b) (z := z) hv)
    rw [capacity,capacity,if_pos (by omega : i ≤ h+1),if_pos (by omega : i ≤ h+1)]
    omega

theorem private_iff (hw : 1 ≤ w) (hs : 2 ≤ s) (ha : 1 ≤ a) :
    JointTree w b z a (family s a) ↔ s ≤ block w (a-1) b z := by
  rw [exact_iff hw hs]
  cases a with
  | zero => omega
  | succ a =>
    rw [capacity,if_pos (by omega : a+1 ≤ a+1),full_private (Nat.le_refl _),Nat.succ_sub_one]
    omega

/-- The sharp width gap persists when both counters are imposed on
the same tree. This is an exact characterization of when it persists. -/
theorem gap_iff (hs : 2 ≤ s) (ha : 1 ≤ a) :
    ((∃ w, JointTree w b z h (family s a)) ∧
      ¬ JointTree (s-1) b z h (family s a)) ↔ h = a ∧ s ≤ block s (a-1) b z := by
  constructor
  · rintro ⟨⟨w,t⟩,no⟩
    have ok := (exact_iff (w := w+1) (by omega) hs).mp
      (t.expand (Nat.le_refl _) (Nat.le_refl _) (by omega))
    by_cases eq : h = a
    · subst h
      have le := clip (v := s) (w := w+1) (i := a) (h := a) (b := b) (z := z)
      refine ⟨rfl,(private_iff (by omega) hs ha).mp ?_⟩
      exact (exact_iff (by omega) hs).mpr (by omega)
    · by_cases tall : a < h
      · have le := clip_extra (w := w+1) (b := b) (z := z) (by omega : 1 ≤ s-1) tall
        exact False.elim (no ((exact_iff (by omega) hs).mpr (by omega)))
      · have zero := full_private (w := w+1) (b := b) (z := z) (by omega : h+1 ≤ a)
        omega
  · rintro ⟨rfl,yes⟩
    refine ⟨⟨s,(private_iff (by omega) hs ha).mpr yes⟩,fun no => ?_⟩
    have := (private_iff (by omega) hs ha).mp no
    unfold block limit at this
    split at this <;> omega

theorem after_gap (hs : 2 ≤ s) (ha : 1 ≤ a) (ok : s ≤ block s (a-1) b z) :
    JointTree (s-1) b z (a+1) (family s a) := by
  have t := ((private_iff (by omega) hs ha).mpr ok).lift (show a ≤ a+1 by omega)
  have tall := clip_extra (w := s) (b := b) (z := z) (by omega : 1 ≤ s-1) (show a < a+1 by omega)
  have le := (exact_iff (by omega) hs).mp t
  apply (exact_iff (by omega) hs).mpr
  omega

theorem pair_capacity (hw : 2 ≤ w) : pure w h 0 z = max 1 (2*h) := by
  induction h generalizing z with
  | zero => rfl
  | succ h ih =>
    rw [pure,Nat.zero_sub,ih,ih,limit,if_pos (by omega)]
    omega

/-- A single large test needs a private row of length 1+ceil(s/2). -/
theorem one_large_iff (hs : 2 ≤ s) (ha : 1 ≤ a) :
    ((∃ w, JointTree w 1 1 h (family s a)) ∧
      ¬ JointTree (s-1) 1 1 h (family s a)) ↔ h = a ∧ s ≤ 2*(a-1) := by
  rw [gap_iff hs ha,block,limit,if_neg (by decide),Nat.sub_self,pair_capacity hs]
  omega

#print axioms first
#print axioms lower
#print axioms upper
#print axioms exact_iff
#print axioms gap_iff
#print axioms after_gap
#print axioms one_large_iff

end HHW.Budget.WidthSharp.Greedy
