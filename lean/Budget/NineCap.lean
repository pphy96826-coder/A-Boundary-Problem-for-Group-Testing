import Budget.Construct

/-!
# A simultaneous bound on width and the number of large pools

The width bound belongs to each node of the same decision tree that
carries the pathwise budget. Removing repeated or extraneous labels can
only decrease both quantities. No assumption of fixed-width tests is made.
-/

namespace HHW.Budget

open HHW.Lower (Valid Touch)

inductive CappedTree (w : Nat) : Nat → Nat → (List Nat → Prop) → Prop where
  | leaf {k h : Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y) : CappedTree w k h P
  | ask {k c h : Nat} {P : List Nat → Prop} (q : List Nat)
      (width : q.length ≤ w) (cost : c ≤ k) (small : q.length ≤ 2 ∨ c < k)
      (no : CappedTree w c h (fun X => P X ∧ ¬ Touch q X))
      (yes : CappedTree w c h (fun X => P X ∧ Touch q X)) : CappedTree w k (h+1) P

/-- A single strategy meeting both the width and pathwise constraints. -/
def Capped (w k n d h : Nat) : Prop :=
  CappedTree w k h (Valid (List.range n) d [])

variable {w k n d h a : Nat} {P Q : List Nat → Prop}

theorem CappedTree.forget (t : CappedTree w k h P) : Tree k h P := by
  induction t with
  | leaf one => exact .leaf one
  | ask q _ cost small _ _ no yes => exact .ask q cost small no yes

theorem Capped.forget (s : Capped w k n d h) : Solvable k n d h :=
  CappedTree.forget s

theorem CappedTree.mono (t : CappedTree w k h P) (sub : ∀ X, Q X → P X) :
    CappedTree w k h Q := by
  induction t generalizing Q with
  | leaf one => exact .leaf (fun X Y hx hy => one X Y (sub X hx) (sub Y hy))
  | ask q width cost small _ _ no yes =>
    exact .ask q width cost small (no (fun X hx => ⟨sub X hx.1,hx.2⟩))
      (yes (fun X hx => ⟨sub X hx.1,hx.2⟩))

/-- Both resource limits may be increased independently. -/
theorem CappedTree.expand {v b : Nat} (t : CappedTree w k h P) (budget : k ≤ b)
    (width : w ≤ v) : CappedTree v b h P := by
  induction t generalizing b with
  | leaf one => exact .leaf one
  | ask q size cost small _ _ no yes =>
    exact .ask q (Nat.le_trans size width) (Nat.le_trans cost budget)
      (small.imp_right (Nat.lt_of_lt_of_le · budget)) (no (Nat.le_refl _)) (yes (Nat.le_refl _))

/-- Any zero-budget strategy is already of width at most two. -/
theorem CappedTree.pair_only (hw : 2 ≤ w) (t : Tree 0 h P) : CappedTree w k h P := by
  generalize zero : 0 = b at t
  induction t with
  | leaf one => exact .leaf one
  | @ask b c h P q cost small _ _ no yes =>
    have le : q.length ≤ 2 := small.resolve_right (by omega)
    exact .ask q (Nat.le_trans le hw) (Nat.le_refl _) (.inl le)
      (no (by omega)) (yes (by omega))

private theorem erasing {X : List Nat} (nd : X.Nodup) (q : List Nat) :
    Touch (q.filter (· != a)) X ↔ Touch q (X.erase a) := by
  constructor
  · rintro ⟨i,ix,iq⟩
    obtain ⟨mem,ne⟩ := List.mem_filter.mp iq
    exact ⟨i,nd.mem_erase_iff.mpr ⟨bne_iff_ne.mp ne,ix⟩,mem⟩
  · rintro ⟨i,ix,iq⟩
    obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp ix
    exact ⟨i,mem,List.mem_filter.mpr ⟨iq,bne_iff_ne.mpr ne⟩⟩

/-- A known defective can be removed without increasing subsequent pool sizes. -/
theorem CappedTree.restore (t : CappedTree w k h P)
    (ok : ∀ X, Q X → X.Nodup ∧ a ∈ X ∧ P (X.erase a)) : CappedTree w k h Q := by
  induction t generalizing Q with
  | leaf one =>
    apply CappedTree.leaf
    intro X Y hx hy
    obtain ⟨_,ax,px⟩ := ok X hx
    obtain ⟨_,ay,py⟩ := ok Y hy
    exact (List.perm_cons_erase ax).trans
      (((one _ _ px py).cons a).trans (List.perm_cons_erase ay).symm)
  | ask q width cost small _ _ no yes =>
    have len := List.length_filter_le (· != a) q
    refine .ask (q.filter (· != a)) (Nat.le_trans len width) cost
      (small.imp_left (Nat.le_trans len ·)) ?_ ?_
    · apply no
      rintro X ⟨hx,miss⟩
      obtain ⟨nd,ax,px⟩ := ok X hx
      exact ⟨nd,ax,px,mt (erasing nd q).mpr miss⟩
    · apply yes
      rintro X ⟨hx,hit⟩
      obtain ⟨nd,ax,px⟩ := ok X hx
      exact ⟨nd,ax,px,(erasing nd q).mp hit⟩

/-- The leading pair construction preserves every width cap at least two. -/
theorem Capped.pair (hw : 2 ≤ w) (no : Capped w k n (d+1) (h+1))
    (yes : Capped w k (n+1) d h) : Capped w k (n+2) (d+1) (h+2) := by
  refine CappedTree.ask [n+1,n] hw (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply CappedTree.mono no
    rintro X ⟨⟨nd,sub,len,ps⟩,miss⟩
    refine ⟨nd,?_,len,ps⟩
    intro i ix
    have lt := List.mem_range.mp (sub ix)
    have out : i ∉ [n+1,n] := fun m => miss ⟨i,ix,m⟩
    simp at out
    exact List.mem_range.mpr (by omega)
  · refine CappedTree.ask [n+1] (by simp; omega) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
    · apply CappedTree.restore (a := n) yes
      rintro X ⟨⟨⟨nd,sub,len,_⟩,hit⟩,miss⟩
      have out : n+1 ∉ X := fun m => miss ⟨n+1,m,List.mem_cons_self⟩
      rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch] at hit
      have nx : n ∈ X := by simpa [Touch,out] using hit
      refine ⟨nd,nx,nd.erase n,?_,by rw [List.length_erase_of_mem nx,len,Nat.add_sub_cancel],by simp⟩
      intro i ix
      have m := List.erase_subset ix
      have lt := List.mem_range.mp (sub m)
      have diff : i ≠ n+1 := fun e => out (e ▸ m)
      exact List.mem_range.mpr (by omega)
    · apply CappedTree.restore (a := n+1) yes
      rintro X ⟨⟨⟨nd,sub,len,_⟩,_⟩,j,jx,jq⟩
      have nx : n+1 ∈ X := (List.mem_singleton.mp jq) ▸ jx
      refine ⟨nd,nx,nd.erase (n+1),?_,
        by rw [List.length_erase_of_mem nx,len,Nat.add_sub_cancel],by simp⟩
      intro i ix
      obtain ⟨diff,m⟩ := nd.mem_erase_iff.mp ix
      have lt := List.mem_range.mp (sub m)
      exact List.mem_range.mpr (by omega)

end HHW.Budget
