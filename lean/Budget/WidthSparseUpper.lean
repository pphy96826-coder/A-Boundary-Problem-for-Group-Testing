import Budget.WidthSparsePath
import Budget.TripleModel
import Budget.JointGrowth

/-!
Test disjoint triples up to saturation of either the positive or
the negative quota. A subsequent path strategy uses only small pools.
-/

namespace HHW.Budget.WidthSparse

open HHW.Lower (Touch)

variable {d n b z h a x y : Nat} {R : Blocks} {U : List Nat}

private theorem negative (t : JointTree 3 b z h (state d R [] U)) :
    JointTree 3 b z h (fun X => state d R [] (a :: x :: y :: U) X ∧ ¬ Touch [a,x,y] X) := by
  apply t.mono
  rintro X ⟨⟨s,sub⟩,no⟩
  refine ⟨s, ?_⟩
  intro i hi
  have mem := sub hi
  simp only [List.nil_append, List.mem_append, List.mem_cons, three] at no mem ⊢
  grind

private theorem positive (t : JointTree 3 b z h (state d (⟨a,x,y⟩ :: R) [] U)) :
    JointTree 3 b z h (fun X => state d R [] (a :: x :: y :: U) X ∧ Touch [a,x,y] X) := by
  apply t.mono
  rintro X ⟨⟨⟨nx,len,hx,_⟩,sub⟩,yes⟩
  refine ⟨⟨nx,len,⟨three.mp yes,hx⟩,trivial⟩, ?_⟩
  exact fun _ hi => (List.perm_append_comm_assoc (deck R) [a,x,y] U).subset (sub hi)

/-- Here z defectives have yet to be accounted for by positive triples.
    The number of negative triples still allowed is b-z+1. -/
theorem front (nd : (deck R ++ U).Nodup) (len : U.length = 3*b+4)
    (rem : R.length + z = d) (le : z ≤ b) :
    JointTree 3 b z (2*d+b) (state d R [] U) := by
  induction b using Nat.strongRecOn generalizing z R U with
  | ind b ih =>
    by_cases done : z = 0
    · have eq : d = R.length := by omega
      rw [eq]
      apply JointTree.pair_only (by decide)
      have t := full R (List.nodup_append.mp nd).1
      exact (t.lift (by omega : _ ≤ 2*R.length+b)).mono (fun _ s => s.1)
    cases b with
    | zero => omega
    | succ b =>
      cases z with
      | zero => contradiction
      | succ z =>
        match U with
        | [] | [_] | [_,_] => simp at len
        | a :: x :: y :: U =>
          simp only [List.length_cons] at len
          have turn := (List.perm_append_comm_assoc (deck R) [a,x,y] U).nodup_iff.mp nd
          have tail : (deck R ++ U).Nodup := by
            simp only [List.cons_append, List.nil_append, List.nodup_cons] at turn
            exact turn.2.2.2
          refine JointTree.ask [a,x,y] (by simp) (Nat.le_succ b) (Nat.le_succ z)
            (.inr ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩) ?_ ?_
          · apply negative
            by_cases exhausted : z = b
            · apply JointTree.pair_only (by decide)
              exact path (R := R) (P := []) tail (by simp; omega) (by omega)
                (by simp; omega) (.inl rfl) (by simp; omega)
            · exact ih b (by omega) tail (by omega) rem (by omega)
          · apply positive
            exact ih b (by omega) (R := ⟨a,x,y⟩ :: R) (U := U) turn
              (by omega) (by simp; omega) (by omega)

/-- Pad with known good items to a population of 3b+4. -/
theorem pad (db : d ≤ b) (size : n ≤ 3*b+4) :
    Joint 3 b d n d (2*d+b) := by
  have t := front (R := []) (U := List.range (3*b+4)) (z := d) (b := b) (d := d)
    List.nodup_range (List.length_range) (by simp) db
  apply t.mono
  rintro X ⟨nx,sub,len,_⟩
  exact ⟨⟨nx,len,trivial,trivial⟩, fun _ hi => (List.range_subset.mpr size) (sub hi)⟩

theorem joint_upper (space : 3*d+2 ≤ n) :
    Joint 3 ((n-2)/3) d n d (2*d+(n-2)/3) :=
  pad (by omega) (by omega)

theorem upper (_hd : 1 ≤ d) (space : 3*d+2 ≤ n) :
    Capped 3 ((n-2)/3) n d (2*d+(n-2)/3) :=
  (joint_upper space).toCapped

/-- The total and positive allowances both equal d for this population. -/
theorem plus_four (d : Nat) : Joint 3 d d (3*d+4) d (3*d) := by
  simpa [show 2*d+d = 3*d by omega] using pad (Nat.le_refl d) (Nat.le_refl _)

def pair (n d : Nat) : Nat := min (n-1) ((n+3*d)/2-1)

def bill (n d b z : Nat) : Nat :=
  if min b z < d then pair n d else
  min (pair n d) (max (2*d + (n-2)/3) ((n+4*d-b-3)/2))

theorem joint_bound (hd : 1 ≤ d) (dn : d < n) :
    Joint 3 b z n d (bill n d b z) := by
  by_cases pairCheaper : pair n d ≤ bill n d b z
  · exact JointTree.pair_only (by decide) ((pair_upper 0 hd dn).lift pairCheaper)
  have enough : d ≤ b ∧ d ≤ z := by
    unfold bill at pairCheaper
    split at pairCheaper <;> omega
  have height : max (2*d + (n-2)/3) ((n+4*d-b-3)/2) ≤ bill n d b z := by
    rw [bill,if_neg (by omega)] at pairCheaper ⊢
    omega
  by_cases small : n ≤ 3*b+4
  · have space : 3*d+2 ≤ n := by unfold pair at pairCheaper; omega
    exact ((joint_upper space).weaken (by omega) enough.2).lift (by omega)
  · have next := (pad enough.1 (Nat.le_refl (3*b+4))).weaken (Nat.le_refl _) enough.2
    have s := Joint.extend (by decide : 2 ≤ 3) (by omega : d < 3*b+4) (by omega) next
      (by omega : 3*b+4 ≤ n)
    exact s.lift (by omega)

#print axioms upper
#print axioms joint_bound
#print axioms plus_four

end HHW.Budget.WidthSparse
