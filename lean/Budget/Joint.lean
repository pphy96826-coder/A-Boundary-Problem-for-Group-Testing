import Budget.NineCap

/-!
# Three bounds on one decision tree

A large query costs one unit on both branches, and a positive large
query consumes an additional unit from a separate allowance.
-/

namespace HHW.Budget

open HHW.Lower (Valid Touch)

inductive JointTree (w : Nat) : Nat → Nat → Nat → (List Nat → Prop) → Prop where
  | leaf {k z h : Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y) : JointTree w k z h P
  | ask {k z c r h : Nat} {P : List Nat → Prop} (q : List Nat)
      (width : q.length ≤ w) (cost : c ≤ k) (positive : r ≤ z)
      (small : q.length ≤ 2 ∨ c < k ∧ r < z)
      (no : JointTree w c z h (fun X => P X ∧ ¬ Touch q X))
      (yes : JointTree w c r h (fun X => P X ∧ Touch q X)) : JointTree w k z (h+1) P

/-- Joint bounds on width, large tests, positive large tests, and height. -/
def Joint (w k z n d h : Nat) : Prop :=
  JointTree w k z h (Valid (List.range n) d [])

variable {w k z n d h a : Nat} {P Q : List Nat → Prop}

theorem JointTree.toCapped (t : JointTree w k z h P) : CappedTree w k h P := by
  induction t with
  | leaf one => exact .leaf one
  | ask q width cost _ small _ _ no yes =>
    exact .ask q width cost (small.imp_right And.left) no yes

theorem JointTree.ofCapped (t : CappedTree w k h P) (le : k ≤ z) : JointTree w k z h P := by
  induction t generalizing z with
  | leaf one => exact .leaf one
  | ask q width cost small _ _ no yes =>
    exact .ask q width cost (Nat.le_trans cost le)
      (small.imp_right fun lt => ⟨lt,Nat.lt_of_lt_of_le lt le⟩)
      (no (Nat.le_trans cost le)) (yes (Nat.le_refl _))

theorem JointTree.mono (t : JointTree w k z h P) (sub : ∀ X, Q X → P X) :
    JointTree w k z h Q := by
  induction t generalizing Q with
  | leaf one => exact .leaf (fun X Y hx hy => one X Y (sub X hx) (sub Y hy))
  | ask q width cost positive small _ _ no yes =>
    exact .ask q width cost positive small (no (fun X hx => ⟨sub X hx.1,hx.2⟩))
      (yes (fun X hx => ⟨sub X hx.1,hx.2⟩))

theorem JointTree.expand {v b p : Nat} (t : JointTree w k z h P)
    (budget : k ≤ b) (positive : z ≤ p) (width : w ≤ v) : JointTree v b p h P := by
  induction t generalizing b p with
  | leaf one => exact .leaf one
  | ask q size cost pos small _ _ no yes =>
    exact .ask q (Nat.le_trans size width) (Nat.le_trans cost budget) (Nat.le_trans pos positive)
      (small.imp_right fun lt => ⟨Nat.lt_of_lt_of_le lt.1 budget, Nat.lt_of_lt_of_le lt.2 positive⟩)
      (no (Nat.le_refl _) positive) (yes (Nat.le_refl _) (Nat.le_refl _))

theorem JointTree.pair_only (hw : 2 ≤ w) (t : Tree 0 h P) : JointTree w k z h P :=
  (JointTree.ofCapped (CappedTree.pair_only (k := 0) hw t) (Nat.zero_le z)).expand
    (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)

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
theorem JointTree.restore (t : JointTree w k z h P)
    (ok : ∀ X, Q X → X.Nodup ∧ a ∈ X ∧ P (X.erase a)) : JointTree w k z h Q := by
  induction t generalizing Q with
  | leaf one =>
    apply JointTree.leaf
    intro X Y hx hy
    obtain ⟨_,ax,px⟩ := ok X hx
    obtain ⟨_,ay,py⟩ := ok Y hy
    exact (List.perm_cons_erase ax).trans
      (((one _ _ px py).cons a).trans (List.perm_cons_erase ay).symm)
  | ask q width cost positive small _ _ no yes =>
    have len := List.length_filter_le (· != a) q
    refine .ask (q.filter (· != a)) (Nat.le_trans len width) cost positive
      (small.imp_left (Nat.le_trans len ·)) ?_ ?_
    · apply no
      rintro X ⟨hx,miss⟩
      obtain ⟨nd,ax,px⟩ := ok X hx
      exact ⟨nd,ax,px,mt (erasing nd q).mpr miss⟩
    · apply yes
      rintro X ⟨hx,hit⟩
      obtain ⟨nd,ax,px⟩ := ok X hx
      exact ⟨nd,ax,px,(erasing nd q).mp hit⟩

/-- The leading pair construction preserves all bounds at width at least two. -/
theorem Joint.pair (hw : 2 ≤ w) (no : Joint w k z n (d+1) (h+1))
    (yes : Joint w k z (n+1) d h) : Joint w k z (n+2) (d+1) (h+2) := by
  refine JointTree.ask [n+1,n] hw (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply JointTree.mono no
    rintro X ⟨⟨nd,sub,len,ps⟩,miss⟩
    refine ⟨nd,?_,len,ps⟩
    intro i ix
    have lt := List.mem_range.mp (sub ix)
    have out : i ∉ [n+1,n] := fun m => miss ⟨i,ix,m⟩
    simp at out
    exact List.mem_range.mpr (by omega)
  · refine JointTree.ask [n+1] (by simp; omega) (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
    · apply JointTree.restore (a := n) yes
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
    · apply JointTree.restore (a := n+1) yes
      rintro X ⟨⟨⟨nd,sub,len,_⟩,_⟩,j,jx,jq⟩
      have nx : n+1 ∈ X := (List.mem_singleton.mp jq) ▸ jx
      refine ⟨nd,nx,nd.erase (n+1),?_,
        by rw [List.length_erase_of_mem nx,len,Nat.add_sub_cancel],by simp⟩
      intro i ix
      obtain ⟨diff,m⟩ := nd.mem_erase_iff.mp ix
      have lt := List.mem_range.mp (sub m)
      exact List.mem_range.mpr (by omega)

end HHW.Budget
