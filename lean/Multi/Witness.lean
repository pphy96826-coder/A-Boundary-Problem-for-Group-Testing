import Lower.Pair

/-!
A quantitative sibling bound for the last-negative argument of
Hwang, Song and Du and Allemann. Here the argument applies at any
negative test, and keeps all newly excluded good items at once.
-/

namespace HHW.Clique.Multi

open Lower

variable {h d i j : Nat} {P : List Nat → Prop}
  {X S E U q : List Nat} {R : List (List Nat)}

private theorem partition_size (E q : List Nat) :
    (E.filter (fun j => decide (j ∉ q))).length +
    (E.filter (fun j => decide (j ∈ q))).length = E.length := by
  induction E with
  | nil => rfl
  | cons j E ih =>
    by_cases jq : j ∈ q <;> simp [jq] at ih ⊢ <;> omega

private theorem single_size (nd : S.Nodup) (all : ∀ j ∈ S, j = i) : S.length ≤ 1 :=
  nd.length_le_of_subset (show S ⊆ [i] from fun j jm => List.mem_singleton.mpr (all j jm))

private theorem upper_step (h : Nat) {s t e : Nat} (le : s ≤ t+1)
    (small : e * 2^t ≤ 2^h) : e * 2^s ≤ 2^(h+1) := by
  apply Nat.le_trans (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by decide : 0 < 2) le))
  rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right 2 small

/-- Any correct tree on a family containing all single substitutions
    of an item in S by an item in E must pay both search costs. -/
theorem swap_bound (t : Tree h P) (nx : X.Nodup) (ns : S.Nodup) (ne : E.Nodup)
    (nonempty : S ≠ []) (sub : S ⊆ X) (outside : ∀ j ∈ E, j ∉ X)
    (all : ∀ i ∈ S, ∀ j ∈ E, P (j :: X.erase i)) :
    E.length * 2^(S.length-1) ≤ 2^h := by
  induction t generalizing S E with
  | @leaf h P one =>
    by_cases z : E = []
    · simp [z]
    obtain ⟨i,im⟩ := List.exists_mem_of_ne_nil S nonempty
    obtain ⟨j,jm⟩ := List.exists_mem_of_ne_nil E z
    have sm : S.length ≤ 1 := by
      apply single_size (i := i) ns
      intro k km
      apply Classical.byContradiction
      intro diff
      have eq := one _ _ (all i im j jm) (all k km j jm)
      have into : i ∈ j :: X.erase k :=
        .tail _ ((List.mem_erase_of_ne (Ne.symm diff)).mpr (sub im))
      rcases List.mem_cons.mp (eq.mem_iff.mpr into) with ij | bad
      · exact outside j jm (ij ▸ sub im)
      · exact nx.not_mem_erase bad
    have em : E.length ≤ 1 := by
      apply single_size (i := j) ne
      intro k km
      have eq := one _ _ (all i im k km) (all i im j jm)
      rcases List.mem_cons.mp (eq.mem_iff.mp (.head _)) with kj | bad
      · exact kj
      · exact False.elim (outside k km (List.erase_subset bad))
    rw [show S.length-1 = 0 by omega,Nat.pow_zero,Nat.mul_one]
    exact Nat.le_trans em (Nat.pow_pos (by decide))
  | @ask h P q _ _ no yes =>
    by_cases hit : ∃ i ∈ S, Touch q (X.erase i)
    · obtain ⟨i,im,k,km,kq⟩ := hit
      obtain ⟨ki,kx⟩ := nx.mem_erase_iff.mp km
      have keep : i ∈ S.erase k := (List.mem_erase_of_ne (Ne.symm ki)).mpr im
      have small := yes (ns.erase k) ne (List.ne_nil_of_mem keep)
        (List.Subset.trans List.erase_subset sub) outside (by
          intro a am j jm
          have ak := (ns.mem_erase_iff.mp am).1
          exact ⟨all a (List.erase_subset am) j jm,
            k,.tail _ ((List.mem_erase_of_ne (Ne.symm ak)).mpr kx),kq⟩)
      apply upper_step h _ small
      by_cases m : k ∈ S
      · rw [List.length_erase_of_mem m]
        omega
      · rw [List.erase_of_not_mem m]
        omega
    · let N := E.filter (fun j => decide (j ∉ q))
      let Y := E.filter (fun j => decide (j ∈ q))
      have l := no ns (show N.Nodup from List.Pairwise.filter _ ne) nonempty sub
        (fun j jm => outside j (List.mem_filter.mp jm).1) (by
          intro i im j jm
          obtain ⟨je,jq⟩ := List.mem_filter.mp jm
          refine ⟨all i im j je,?_⟩
          intro ht
          rcases Pair.touch_cons.mp ht with m | m
          · exact (of_decide_eq_true jq) m
          · exact hit ⟨i,im,m⟩)
      have r := yes ns (show Y.Nodup from List.Pairwise.filter _ ne) nonempty sub
        (fun j jm => outside j (List.mem_filter.mp jm).1) (by
          intro i im j jm
          obtain ⟨je,jq⟩ := List.mem_filter.mp jm
          exact ⟨all i im j je,j,.head _,of_decide_eq_true jq⟩)
      have eq : N.length + Y.length = E.length := partition_size E q
      rw [← eq,Nat.add_mul,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add l r

/-- On a fixed negative path, erasing an unwitnessed defective
    preserves every positive answer obtained before the current test. -/
def Unwitnessed (R : List (List Nat)) (X : List Nat) (i : Nat) : Prop :=
  ∀ p ∈ R, Touch p (X.erase i)

/-- Let U be the ground set after earlier negatives, R the earlier
    positive pools including any prior constraints, q the current test,
    X any possible input giving a negative answer, S a nonempty set of
    its unwitnessed defectives, and E any set of newly excluded items.
    The positive subtree of height h satisfies this product bound. -/
theorem sibling_bound (t : Solve h U d (q :: R)) (hx : Valid U d R X)
    (miss : ¬ Touch q X) (ns : S.Nodup) (ne : E.Nodup) (nonempty : S ≠ [])
    (sub : S ⊆ X) (unseen : ∀ i ∈ S, Unwitnessed R X i)
    (inside : E ⊆ U) (newly : E ⊆ q) :
    E.length * 2^(S.length-1) ≤ 2^h := by
  have outside : ∀ j ∈ E, j ∉ X := fun j jm jx => miss ⟨j,jx,newly jm⟩
  apply swap_bound t hx.1 ns ne nonempty sub outside
  intro i im j jm
  have e := List.perm_cons_erase (sub im)
  refine ⟨List.nodup_cons.mpr ⟨fun m => outside j jm (List.erase_subset m),hx.1.erase _⟩,
    ?_,e.length_eq.symm.trans hx.2.2.1,?_⟩
  · intro k km
    rcases List.mem_cons.mp km with rfl | m
    · exact inside jm
    · exact hx.2.1 (List.erase_subset m)
  · intro p pm
    rcases List.mem_cons.mp pm with rfl | m
    · exact ⟨j,.head _,newly jm⟩
    · exact Pair.touch_cons.mpr (.inr (unseen i im p m))

/-- Family of all single substitutions, up to list order. -/
def Swaps (X S E Y : List Nat) : Prop :=
  ∃ i ∈ S, ∃ j ∈ E, Y.Perm (j :: X.erase i)

private theorem find_column (Z : List Nat) (outside : ∀ j ∈ E, j ∉ Z)
    (size : E.length ≤ 2^h) :
    Tree h (fun Y => ∃ j ∈ E, Y.Perm (j :: Z)) := by
  induction h generalizing E with
  | zero =>
    apply Tree.leaf
    rintro X Y ⟨i,ix,ex⟩ ⟨j,jy,ey⟩
    have eq : i = j := by
      cases E with
      | nil => contradiction
      | cons k E =>
        have e : E = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons,Nat.pow_zero] at size; omega)
        subst E
        exact (List.mem_singleton.mp ix).trans (List.mem_singleton.mp jy).symm
    exact ex.trans (eq.symm ▸ ey.symm)
  | succ h ih =>
    let q := E.take (2^h)
    have l := ih (E := E.drop (2^h))
      (fun j jm => outside j (List.drop_subset _ _ jm))
      (by rw [List.length_drop]; rw [Nat.pow_succ,Nat.mul_two] at size; omega)
    have r := ih (E := q) (fun j jm => outside j (List.take_subset _ _ jm))
      (by unfold q; rw [List.length_take]; omega)
    refine .ask q (l.mono ?_) (r.mono ?_)
    · rintro Y ⟨⟨j,je,eq⟩,miss⟩
      refine ⟨j,?_,eq⟩
      have mem : j ∈ q ++ E.drop (2^h) := by simpa [q] using je
      rcases List.mem_append.mp mem with m | m
      · exact False.elim (miss ⟨j,eq.mem_iff.mpr (.head _),m⟩)
      · exact m
    · rintro Y ⟨⟨j,_,eq⟩,k,ky,kq⟩
      refine ⟨j,?_,eq⟩
      rcases List.mem_cons.mp (eq.mem_iff.mp ky) with kj | kz
      · exact kj ▸ kq
      · exact False.elim (outside k (List.take_subset _ _ kq) kz)

private theorem solve_swaps (nx : X.Nodup) (ns : S.Nodup) (nonempty : S ≠ [])
    (sub : S ⊆ X) (outside : ∀ j ∈ E, j ∉ X)
    (bound : E.length * 2^(S.length-1) ≤ 2^h) : Tree h (Swaps X S E) := by
  by_cases empty : E = []
  · subst E
    exact .leaf (by simp [Swaps])
  induction S generalizing h with
  | nil => contradiction
  | cons k S ih =>
    have one (h) (cap : E.length ≤ 2^h) :=
      find_column (X.erase k) (E := E) (fun j jm m => outside j jm (List.erase_subset m)) cap
    by_cases z : S = []
    · subst S
      apply (one h (by simpa using bound)).mono
      rintro Y ⟨i,im,j,jm,eq⟩
      exact ⟨j,jm,(List.mem_singleton.mp im) ▸ eq⟩
    obtain ⟨ks,ns'⟩ := List.nodup_cons.mp ns
    have pos := List.length_pos_iff.mpr z
    have exp : (k :: S).length-1 = (S.length-1)+1 := by simp; omega
    rw [exp,Nat.pow_succ,← Nat.mul_assoc] at bound
    cases h with
    | zero =>
      have := Nat.mul_pos (List.length_pos_iff.mpr empty)
        (Nat.pow_pos (n := S.length-1) (by decide : 0 < 2))
      rw [Nat.pow_zero] at bound
      omega
    | succ h =>
      rw [Nat.pow_succ] at bound
      have small := Nat.le_of_mul_le_mul_right bound (by decide)
      have l := one h (Nat.le_trans (Nat.le_mul_of_pos_right _
        (Nat.pow_pos (by decide : 0 < 2))) small)
      have r := ih ns' z (fun _ m => sub (.tail _ m)) small
      refine .ask [k] (l.mono ?_) (r.mono ?_)
      · rintro Y ⟨⟨i,im,j,jm,eq⟩,miss⟩
        rcases List.mem_cons.mp im with rfl | m
        · exact ⟨j,jm,eq⟩
        · have ki : k ≠ i := fun e => ks (e.symm ▸ m)
          exact False.elim (miss ⟨k,eq.mem_iff.mpr (.tail _
            ((List.mem_erase_of_ne ki).mpr (sub (.head _)))),.head _⟩)
      · rintro Y ⟨⟨i,im,j,jm,eq⟩,a,ay,aq⟩
        have ky := (List.mem_singleton.mp aq) ▸ ay
        rcases List.mem_cons.mp im with ik | m
        · subst i
          exfalso
          rcases List.mem_cons.mp (eq.mem_iff.mp ky) with kj | bad
          · exact outside j jm (kj ▸ sub (.head _))
          · exact nx.not_mem_erase bad
        · exact ⟨i,m,j,jm,eq⟩

/-- The product inequality is exact on this rectangular subfamily. -/
theorem swaps_iff (nx : X.Nodup) (ns : S.Nodup) (ne : E.Nodup)
    (nonempty : S ≠ []) (sub : S ⊆ X) (outside : ∀ j ∈ E, j ∉ X) :
    Tree h (Swaps X S E) ↔ E.length * 2^(S.length-1) ≤ 2^h :=
  ⟨fun t => swap_bound t nx ns ne nonempty sub outside
    (fun i im j jm => ⟨i,im,j,jm,List.Perm.refl _⟩),
   solve_swaps nx ns nonempty sub outside⟩

#print axioms swap_bound
#print axioms sibling_bound
#print axioms swaps_iff

end HHW.Clique.Multi
