import Single.Witness

/-! Exact savings from knowing a triple is positive, and the reduction
    of a whole tail of the strict conjecture to the three local states. -/
namespace HHW.Single

variable {s d t n : Nat}

/-- At the second size past the boundary a known triple saves exactly
    one test, regardless of the size of the next boundary increment. -/
theorem three_second (hd : 1 ≤ d) : H 3 (B d+2) d + 1 = M (B d+2) d := by
  have bd := (B_bounds hd).1
  have cost := Profile.next2 hd
  by_cases short : q d = none
  · have jump := (q_infinite hd).mp short
    have ub := (q_infinite_iff_three hd).mp short
    have lb := cost_after hd (by decide : 2 ≤ 3)
    rw [if_pos (p_three hd short)] at lb
    have := H_n_mono 3 d (by omega : B d+1 ≤ B d+2)
    omega
  · have jump := ((Profile.jump hd).1).resolve_left (mt (q_infinite hd).mpr short)
    have lb := mt (q_infinite_iff_three hd).mpr short
    have q3 : Fits 3 (q d) := by
      cases eq : q d with
      | none => contradiction
      | some k =>
        have size := p_lt_q hd
        rw [eq] at size
        change p d+1 ≤ k at size
        change 3 ≤ k
        have := (p_spec hd).1
        omega
    have ub := (q_spec hd (by decide : 2 ≤ 3)).mpr q3
    unfold Q at ub
    omega

/-- Among the three consecutive sizes from B through B+2, failure to
    save one test from a positive triple can occur only in the middle.
    It then forces the maximum initial query size there to be two. -/
theorem three_band (hd : 2 ≤ d) (lo : B d ≤ n) (hi : n ≤ B d+2) :
    H 3 n d + 1 = M n d ↔ n ≠ B d+1 ∨ 3 ≤ p d := by
  have hd' : 1 ≤ d := by omega
  have := (B_bounds hd').1
  rcases (show n = B d ∨ n = B d+1 ∨ n = B d+2 by omega) with rfl | rfl | rfl
  · rw [three_at hd, (B_iff hd' (B_spec hd').1).mpr (Nat.le_refl _)]
    omega
  · rw [cost_after hd' (by decide), Profile.next1 hd']
    split <;> omega
  · rw [three_second hd']
    omega

/-- Starting with any known increment by three, all subsequent
    increments are three exactly when the local witnesses never occur. -/
theorem no_more_drops (ht : 1 ≤ t) (initial : B (t+1) = B t+3) :
    (∀ d, t ≤ d → B (d+1) = B d+3) ↔ (∀ d, t ≤ d → ¬ Local d) := by
  constructor
  · intro high d td witness
    have now := high d td
    have next := high (d+1) (by omega)
    have short := (local_iff (by omega) now).mpr witness
    change B (d+1+1) = B d+5 at short
    omega
  · intro no d td
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le td
    clear td
    induction k with
    | zero => exact initial
    | succ k ih =>
      have small := mt (local_iff (by omega : 1 ≤ t+k) ih).mp (no (t+k) (by omega))
      have cases := (Profile.jump (by omega : 1 ≤ t+k+1)).1
      change B (t+k+1+1) ≠ B (t+k)+5 at small
      change B (t+k+1+1) = B (t+k+1)+3
      omega

/-- Two consecutive verified endpoints suffice as the starting data.
    The right-hand side needs no hypotheses on the intervening jumps. -/
theorem strict_tail_iff (ht : 9 ≤ t) (base : B t = 3*t-1)
    (next : B (t+1) = 3*t+2) :
    (∀ d n, t ≤ d → d < n → (M n d = n-1 ↔ n < 3*d)) ↔
      (∀ d, t ≤ d → ¬ Local d) := by
  rw [← no_more_drops (by omega : 1 ≤ t) (by omega)]
  constructor
  · intro rule
    have eq (d : Nat) (td : t ≤ d) : B d = 3*d-1 := by
      have test := rule d (3*d-1) td (by omega)
      rw [B_iff (by omega) (by omega)] at test
      have := B_strict (by omega : 9 ≤ d)
      omega
    intro d td
    have := eq d td
    have := eq (d+1) (by omega)
    omega
  · intro high d n td lt
    have eq : B d = 3*d-1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le td
      clear td lt
      induction k with
      | zero => exact base
      | succ k ih =>
        change B (t+k+1) = 3*(t+k+1)-1
        rw [high _ (by omega),ih]
        omega
    rw [B_iff (by omega) lt,eq]
    omega

#print axioms three_second
#print axioms three_band
#print axioms no_more_drops
#print axioms strict_tail_iff

end HHW.Single
