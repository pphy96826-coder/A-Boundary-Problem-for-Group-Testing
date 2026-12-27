import Budget.WidthSparseLift
import Budget.WidthSparseCertificates
import Budget.CompactTriples

/-!
# All population sizes at nine defectives

Use consecutive disjoint triples until the required number of negatives
has been reached. The original 29-item tree supplies seven continuations,
and two more suffice for all larger populations.
-/

namespace HHW.Budget.WidthSparse

open HHW.Lower (Touch Valid)

variable {r k b z h n : Nat} {R : Blocks} {U : List Nat}

private theorem readRoot {p q : Nat} {masks : List Nat}
    (s : Joint.goal 29 536870911 9 h p q 3 masks)
    (eq : masks.map (Nine.labels 29) = requirements k 0)
    (pb : p ≤ b) (qz : q ≤ z) :
    JointTree 3 b z h (Valid (List.range 29) 9 (requirements k 0)) := by
  rw [← eq, ← show Nine.labels 29 536870911 = List.range 29 by decide +kernel]
  exact Joint.expand s pb qz (Nat.le_refl _)

open Joint.CompactProof Joint.WidthSparseCertificates in
theorem rowNine (small : k ≤ 8) :
    JointTree 3 (14-k) (12-k) (26-k) (Valid (List.range 29) 9 (requirements k 0)) := by
  match k with
  | 0 => exact readRoot c522 (by decide +kernel) (by decide) (by decide)
  | 1 => exact readRoot c521 (by decide +kernel) (by decide) (by decide)
  | 2 => exact readRoot c520 (by decide +kernel) (by decide) (by decide)
  | 3 => exact readRoot c519 (by decide +kernel) (by decide) (by decide)
  | 4 => exact readRoot c518 (by decide +kernel) (by decide) (by decide)
  | 5 => exact readRoot c517 (by decide +kernel) (by decide) (by decide)
  | 6 => exact readRoot c516 (by decide +kernel) (by decide) (by decide)
  | 7 => exact readRoot cond7 (by decide +kernel) (by decide) (by decide)
  | 8 => exact readRoot cond8 (by decide +kernel) (by decide) (by decide)
  | _+9 => omega

private theorem splitNine {a x y : Nat}
    (no : JointTree 3 b (z+1) h (state 9 R [] U))
    (yes : JointTree 3 b z h (state 9 (⟨a,x,y⟩ :: R) [] U)) :
    JointTree 3 (b+1) (z+1) (h+1) (state 9 R [] (a :: x :: y :: U)) := by
  refine JointTree.ask [a,x,y] (by simp) (Nat.le_succ b) (Nat.le_succ z)
    (.inr ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩) ?_ ?_
  · apply no.mono
    rintro X ⟨⟨s,sub⟩,miss⟩
    refine ⟨s, ?_⟩
    intro i hi
    have mem := sub hi
    simp only [List.nil_append, List.mem_append, List.mem_cons, three] at miss mem ⊢
    grind
  · apply yes.mono
    rintro X ⟨⟨⟨nx,len,hx,_⟩,sub⟩,hit⟩
    refine ⟨⟨nx,len,⟨three.mp hit,hx⟩,trivial⟩, ?_⟩
    exact fun _ hi => (List.perm_append_comm_assoc (deck R) [a,x,y] U).subset (sub hi)

/-- There are nine defectives. Here r counts negative triples still needed
    to reduce the remaining population to 29. -/
theorem nineFront (nd : (deck R ++ U).Nodup)
    (size : 3*R.length + U.length = 29+3*r)
    (small : R.length ≤ 9) (legal : R.length < 9 ∨ 0 < r)
    (height : h+R.length = 26+r) (total : b+R.length = 14+r)
    (positive : z+R.length = 12) : JointTree 3 b z h (state 9 R [] U) := by
  induction h using Nat.strongRecOn generalizing r R U b z with
  | ind h ih =>
    by_cases done : R.length = 9
    · apply JointTree.pair_only (by decide)
      have t := (full R (List.nodup_append.mp nd).1).lift (by omega : 2*R.length ≤ h)
      rw [done] at t
      exact t.mono (fun _ s => s.1)
    cases r with
    | zero =>
      rw [show h = 26-R.length by omega, show b = 14-R.length by omega,
        show z = 12-R.length by omega]
      exact locate nd (by simp; omega : (deck R ++ U).length = 29) (rowNine (by omega))
    | succ r =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
      obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
      match U with
      | [] | [_] | [_,_] => simp only [List.length_cons,List.length_nil] at size; omega
      | a :: x :: y :: U =>
        simp only [List.length_cons] at size
        have turn := (List.perm_append_comm_assoc (deck R) [a,x,y] U).nodup_iff.mp nd
        have tail : (deck R ++ U).Nodup := by
          simp only [List.cons_append, List.nil_append, List.nodup_cons] at turn
          exact turn.2.2.2
        apply splitNine
        · exact ih j (by omega) (r := r) tail (by omega) small (.inl (by omega))
            (by omega) (by omega) positive
        · exact ih j (by omega) (r := r+1) (R := ⟨a,x,y⟩ :: R) (U := U) turn
            (by simp only [List.length_cons]; omega) (by simp; omega) (.inr (by omega))
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            (by simp only [List.length_cons]; omega)

theorem nine_upper (size : n ≤ 29+3*r) : Joint 3 (14+r) 12 n 9 (26+r) := by
  have t := nineFront (R := []) (U := List.range (29+3*r)) (r := r)
    (h := 26+r) (b := 14+r) (z := 12) List.nodup_range (by simp)
    (by decide) (.inl (by decide)) rfl rfl rfl
  apply t.mono
  rintro X ⟨nx,sub,len,_⟩
  exact ⟨⟨nx,len,trivial,trivial⟩,fun _ hi => (List.range_subset.mpr size) (sub hi)⟩

private theorem shortNine (check : ∀ b, ¬ Capped 3 b 26 8 23) :
    ¬ Capped 3 b 27 9 25 := by
  intro t
  obtain ⟨k,eq,s⟩ := Capped.shortStep (by decide : 2 ≤ 3) (by decide : 9 < 27)
    (by decide : 25 < 26) t
  exact check _ (s.lift (by omega))

theorem nine_lower (check : ∀ b, ¬ Capped 3 b 26 8 23) (dn : 9 < n)
    (s : Capped 3 b n 9 h) : min (n-1) (17+n/3) ≤ h := by
  induction h using Nat.strongRecOn generalizing b n with
  | ind h ih =>
    by_cases near : n ≤ 27
    · apply Nat.le_of_not_lt
      intro short
      have t := Capped.extend (by decide : 2 ≤ 3) dn (by omega) s near
      exact shortNine check (t.lift (by omega))
    by_cases close : n ≤ 29
    · have t : Capped 3 b 27 9 h := by
        rcases (show n = 28 ∨ n = 29 by omega) with rfl|rfl
        · exact s.down_n
        · exact s.down_n.down_n
      apply Nat.le_of_not_lt
      intro short
      exact shortNine check (t.lift (by omega))
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨k,rfl,_⟩ := Capped.compressFull dn s
      obtain ⟨c,q,size,_,_,no,_⟩ := Capped.first dn s
      have bound := ih k (by omega) (by omega : 9 < n+1-q) no
      omega

theorem nine_iff (check : ∀ b, ¬ Capped 3 b 26 8 23) (dn : 9 < n) :
    WidthOnly 3 n 9 h ↔ min (n-1) (17+n/3) ≤ h := by
  constructor
  · intro s
    exact nine_lower check dn (WidthOnly.iff_capped.mp s)
  · intro le
    by_cases small : n ≤ 27
    · have t : Capped 3 0 n 9 (n-1) := Capped.individual (by decide)
      exact t.width_only.lift (by omega)
    · exact (nine_upper (r := n/3-9) (by omega : n ≤ 29+3*(n/3-9))).width_only.lift
        (by omega)

#print axioms rowNine
#print axioms nine_upper
#print axioms nine_iff

end HHW.Budget.WidthSparse
