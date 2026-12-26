import Budget.PairEven

/-!
# Two-item tests with one more defective than good item

Put n = 2r+3 and d = r+2. After r+1 disjoint positive pairs the unpaired
item r+1 is tested with the two adjacent labels r and r+2. If either test
is negative, the middle triple is completely known and exactly one of the
r outer pairs has both endpoints defective.

The results below handle this branch. Singleton queries in the auxiliary
zero-budget tree are all implemented with the certified good item r+1.
-/

namespace HHW.ExactPairs.Odd

open HHW.Lower (Touch)

variable {P R : List Nat → Prop} {X Y L : List Nat} {r i j p y h : Nat}

abbrev Opened (r : Nat) := Sweep.Marked (2*r+3) (r+2) (r+1) 0
abbrev high (r i : Nat) := 2*r+3-i-1

/-- Information from a list of singleton tests is available in every
continuation as agreement on membership of all tested labels. -/
theorem probe (q : List Nat)
    (cont : ∀ R : List Nat → Prop, (∀ X, R X → P X) →
      (∀ X Y, R X → R Y → ∀ i ∈ q, i ∈ X ↔ i ∈ Y) → Budget.Tree 0 h R) :
    Budget.Tree 0 (h+q.length) P := by
  induction q generalizing P with
  | nil => exact cont P (fun _ hx => hx) (by simp)
  | cons i q ih =>
    refine Budget.Tree.ask [i] (Nat.le_refl _) (.inl (by simp)) ?_ ?_
    · apply ih
      intro R sub agree
      apply cont R (fun X hx => (sub X hx).1)
      intro X Y hx hy j hj
      rcases List.mem_cons.mp hj with rfl | old
      · have mx : j ∉ X := fun m => (sub X hx).2 ⟨j,m,List.mem_cons_self⟩
        have my : j ∉ Y := fun m => (sub Y hy).2 ⟨j,m,List.mem_cons_self⟩
        simp [mx,my]
      · exact agree X Y hx hy j old
    · apply ih
      intro R sub agree
      apply cont R (fun X hx => (sub X hx).1)
      intro X Y hx hy j hj
      rcases List.mem_cons.mp hj with rfl | old
      · have mx := (sub X hx).2
        have my := (sub Y hy).2
        simp [Touch] at mx my
        simp [mx,my]
      · exact agree X Y hx hy j old

theorem perm_of_size (nx : X.Nodup) (ny : Y.Nodup) (sub : X ⊆ Y)
    (len : X.length = Y.length) : X.Perm Y := by
  apply (List.perm_ext_iff_of_nodup nx ny).mpr
  intro i
  refine ⟨fun m => sub m, fun m => ?_⟩
  by_cases mem : i ∈ X
  · exact mem
  have many := (List.nodup_cons.mpr ⟨mem,nx⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨m,sub⟩)
  rw [List.length_cons] at many
  omega

private theorem response {q : List Nat} (out : i ∉ L) (perm : X.Perm (i :: L)) :
    Touch q [i] ↔ Touch (q.filter (fun j => j ∉ L)) X := by
  constructor
  · rintro ⟨j, ij, jq⟩
    have eq := List.mem_singleton.mp ij
    subst j
    exact ⟨i,perm.symm.subset List.mem_cons_self,
      List.mem_filter.mpr ⟨jq,decide_eq_true out⟩⟩
  · rintro ⟨j, jx, jq⟩
    obtain ⟨mem,notMem⟩ := List.mem_filter.mp jq
    have eq := (List.mem_cons.mp (perm.subset jx)).resolve_right (of_decide_eq_true notMem)
    exact ⟨j,List.mem_singleton.mpr eq,mem⟩

/-- Restore an arbitrary list of already identified defectives around
a one-defective strategy, removing them from every later test. -/
private theorem one_extra (t : Budget.Tree 0 h R)
    (ok : ∀ X, P X → ∃ i, R [i] ∧ i ∉ L ∧ X.Perm (i :: L)) : Budget.Tree 0 h P := by
  generalize zero : 0 = b at t
  induction t generalizing P with
  | leaf one =>
    apply Budget.Tree.leaf
    intro X Y hx hy
    obtain ⟨i,hi,_,px⟩ := ok X hx
    obtain ⟨j,hj,_,py⟩ := ok Y hy
    have eq : i = j := List.mem_singleton.mp ((one _ _ hi hj).subset List.mem_cons_self)
    subst j
    exact px.trans py.symm
  | @ask b c h R q cost small _ _ no yes =>
    have cz : 0 = c := by omega
    refine Budget.Tree.ask (q.filter (fun j => j ∉ L)) cost
      (.inl (Nat.le_trans (List.length_filter_le _ _) (small.resolve_right (by omega)))) ?_ ?_
    · apply no _ cz
      rintro X ⟨hx,miss⟩
      obtain ⟨i,hi,out,perm⟩ := ok X hx
      exact ⟨i,⟨hi,mt (response out perm).mp miss⟩,out,perm⟩
    · apply yes _ cz
      rintro X ⟨hx,hit⟩
      obtain ⟨i,hi,out,perm⟩ := ok X hx
      exact ⟨i,⟨hi,(response out perm).mpr hit⟩,out,perm⟩

private def pick (r : Nat) (Z : List Nat) (j : Nat) : Nat :=
  if high r j ∈ Z then high r j else j

/-- After testing all high endpoints, one representative of each outer
pair is known to be defective. The remaining defective is a low endpoint. -/
private theorem residual (hr : 2 ≤ r) (lo : r ≤ y) (hi : y ≤ r+2)
    (base : ∀ X, P X → Opened r X)
    (center : ∀ X, P X → y ∈ X ∧ ∀ i, r ≤ i → i ≤ r+2 → i ∈ X → i = y)
    (agree : ∀ X Y, P X → P Y → ∀ i ∈ (List.range r).map (high r), i ∈ X ↔ i ∈ Y) :
    Budget.Tree 0 ((r+3)/2-1) P := by
  by_cases existsX : ∃ Z, P Z
  case neg => exact .leaf (fun X _ hx _ => False.elim (existsX ⟨X,hx⟩))
  obtain ⟨Z,hz⟩ := existsX
  let L := y :: (List.range r).map (pick r Z)
  have nd : L.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro m
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp m
      have := List.mem_range.mp hj
      unfold pick high at eq
      split at eq <;> omega
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j a b ne
      have := List.mem_range.mp a
      have := List.mem_range.mp b
      unfold pick high
      split <;> split <;> omega
  have len : L.length = r+1 := by simp [L]
  have seed := ((Budget.last_one 0).upper (by decide) (Nat.le_refl _) (by omega : 1 < r))
  refine one_extra (L := L) (seed.lift (by omega : _ ≤ (r+3)/2-1)) ?_
  intro X hx
  have mark := base X hx
  have seen (j : Nat) (lt : j < r) : high r j ∈ Z ↔ high r j ∈ X :=
    agree Z X hz hx _ (List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩)
  have sub : L ⊆ X := by
    intro i ix
    rcases List.mem_cons.mp ix with rfl | im
    · exact (center X hx).1
    obtain ⟨j,jr,rfl⟩ := List.mem_map.mp im
    have lt := List.mem_range.mp jr
    unfold pick
    split
    · exact (seen j lt).mp (by assumption)
    · exact (mark.2 j (Nat.zero_le _) (by omega)).resolve_right
        (mt (seen j lt).mpr (by assumption))
  have more : ∃ i, i ∈ X ∧ i ∉ L := by
    by_cases ok : ∃ i, i ∈ X ∧ i ∉ L
    · exact ok
    have rev : X ⊆ L := by
      intro i ix
      by_cases il : i ∈ L
      · exact il
      · exact False.elim (ok ⟨i,ix,il⟩)
    have le := mark.1.1.length_le_of_subset rev
    rw [mark.1.2.2.1,len] at le
    omega
  obtain ⟨i,ix,il⟩ := more
  have ir : i < r := by
    apply Nat.lt_of_not_ge
    intro large
    by_cases mid : i ≤ r+2
    · exact il ((center X hx).2 i large mid ix ▸ (List.mem_cons_self : y ∈ L))
    have lt := List.mem_range.mp (mark.1.2.1 ix)
    let j := 2*r+3-i-1
    have jr : j < r := by omega
    have eq : high r j = i := by unfold high; omega
    have zj := (seen j jr).mpr (eq.symm ▸ ix)
    exact il (List.mem_cons.mpr (.inr (List.mem_map.mpr
      ⟨j,List.mem_range.mpr jr,by rw [pick,if_pos zj,eq]⟩)))
  refine ⟨i,⟨by simp, ?_, by simp, by simp⟩,il,?_⟩
  · simpa using ir
  · apply (perm_of_size (List.nodup_cons.mpr ⟨il,nd⟩) mark.1.1
      (List.cons_subset.mpr ⟨ix,sub⟩) ?_).symm
    rw [List.length_cons,len,mark.1.2.2.1]
    omega

/-- When one central pair is known good, only one central label can be
defective. Use the middle original label to pad all singleton tests. -/
theorem clear_center (hr : 2 ≤ r)
    (which : (p = r ∧ y = r+2) ∨ (p = r+2 ∧ y = r))
    (base : ∀ X, P X → Opened r X)
    (miss : ∀ X, P X → ¬ Touch [r+1,p] X) :
    Tree (2*r+3) (r+(r+3)/2-1) P := by
  have good : ∀ X, P X → r+1 ∉ X :=
    fun X hx m => miss X hx ⟨r+1,m,List.mem_cons_self⟩
  have mid : ∀ X, P X → y ∈ X ∧ ∀ i, r ≤ i → i ≤ r+2 → i ∈ X → i = y := by
    intro X hx
    have out : p ∉ X := fun m => miss X hx ⟨p,m,by simp⟩
    have touched := (base X hx).2 r (Nat.zero_le _) (by omega)
    rw [show 2*r+3-r-1 = r+2 by omega] at touched
    constructor
    · rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact touched.resolve_left out
      · exact touched.resolve_right out
    · intro i lo hi mem
      have pi : i ≠ p := fun e => out (e ▸ mem)
      have zi : i ≠ r+1 := fun e => good X hx (e ▸ mem)
      omega
  apply padded (by omega : r+1 < 2*r+3) (fun X hx => (base X hx).1.2.1) good
  rw [show r+(r+3)/2-1 = ((r+3)/2-1)+((List.range r).map (high r)).length by
    rw [List.length_map,List.length_range]; omega]
  apply probe
  intro R sub agree
  exact residual hr (by omega : r ≤ y) (by omega) (fun X hx => base X (sub X hx))
    (fun X hx => mid X (sub X hx)) agree

end HHW.ExactPairs.Odd
