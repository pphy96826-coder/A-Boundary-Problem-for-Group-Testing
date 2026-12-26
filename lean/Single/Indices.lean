import Single.Boundary
import Profile

/-! Two cutoff sizes at the two instances immediately beyond B(d).
    For q, the value none denotes infinity. -/
namespace HHW.Single

variable {s r d k : Nat}

def P (d s : Nat) : Prop := H s (B d+1) d ≤ B d-2
def Q (d s : Nat) : Prop := H s (B d+2) d ≤ B d-1

theorem P_iff_C (hd : 1 ≤ d) (hs : 2 ≤ s) :
    P d s ↔ C s (d+1) ≤ B d+1 := by
  have := (B_bounds hd).1
  have := step_iff hs hd (by omega : d+1 < B d+1)
  unfold P
  omega

theorem Q_iff_C (hd : 1 ≤ d) (hs : 2 ≤ s) :
    Q d s ↔ C s (d+1) ≤ B d+2 := by
  have := (B_bounds hd).1
  have := step_iff hs hd (by omega : d+1 < B d+2)
  unfold Q
  omega

private theorem exists_p (hd : 1 ≤ d) :
    ∃ k, 2 ≤ k ∧ ∀ i, 2 ≤ i → (P d i ↔ i ≤ k) := by
  have := (B_bounds hd).1
  apply cutoff (b := B d+1) _ (by omega) _ _
  · exact (P_iff_C hd (by decide)).mpr (Nat.le_of_eq (C_two hd))
  · unfold P
    rw [H_auto hd (by omega),Profile.next1 hd]
    omega
  · intro i j _ ij
    exact Nat.le_trans (H_s_mono _ _ ij)

/-- Largest admissible pool at the first size after the boundary. -/
noncomputable def p (d : Nat) :=
  if hd : 1 ≤ d then Classical.choose (exists_p hd) else 0

theorem p_spec (hd : 1 ≤ d) :
    2 ≤ p d ∧ ∀ i, 2 ≤ i → (P d i ↔ i ≤ p d) := by
  rw [p,dif_pos hd]
  exact Classical.choose_spec (exists_p hd)

theorem p_iff (hd : 1 ≤ d) (hs : 2 ≤ s) : s ≤ p d ↔ C s (d+1) ≤ B d+1 :=
  ((p_spec hd).2 s hs).symm.trans (P_iff_C hd hs)

theorem p_bounds (hd : 1 ≤ d) : 2 ≤ p d ∧ p d < B d+1 := by
  have lo := (p_spec hd).1
  refine ⟨lo,?_⟩
  have hp := ((p_spec hd).2 _ lo).mpr (Nat.le_refl _)
  have := (B_bounds hd).1
  unfold P at hp
  apply Nat.lt_of_not_ge
  intro bad
  rw [H_auto hd (by omega), Profile.next1 hd] at hp
  omega

private theorem exists_q (hd : 1 ≤ d) (large : B (d+1) = B d+3) :
    ∃ k, 2 ≤ k ∧ ∀ i, 2 ≤ i → (Q d i ↔ i ≤ k) := by
  have := (B_bounds hd).1
  apply cutoff (b := B d+2) _ (by omega) _ _
  · rw [Q_iff_C hd (by decide), C_two hd]
    omega
  · unfold Q
    rw [H_auto hd (by omega), (Profile.jump hd).2.mp large]
    omega
  · intro i j _ ij
    exact Nat.le_trans (H_s_mono _ _ ij)

/-- Largest admissible pool at the second size, with none for infinity. -/
noncomputable def q (d : Nat) : Option Nat :=
  if h : 1 ≤ d ∧ B (d+1) = B d+3 then some (Classical.choose (exists_q h.1 h.2)) else none

/-- The infinite endpoint exceeds every finite size. -/
def Fits (s : Nat) (k : Option Nat) : Prop := s ≤ k.getD s

theorem q_infinite (hd : 1 ≤ d) : q d = none ↔ B (d+1) = B d+2 := by
  have jump := (Profile.jump hd).1
  unfold q
  split
  · simp
    omega
  · simp
    omega

theorem q_finite (hd : 1 ≤ d) (fin : q d = some k) :
    B (d+1) = B d+3 ∧ 2 ≤ k ∧ ∀ i, 2 ≤ i → (Q d i ↔ i ≤ k) := by
  have large : B (d+1) = B d+3 := ((Profile.jump hd).1).resolve_left
    (fun eq => by rw [(q_infinite hd).mpr eq] at fin; contradiction)
  rw [q,dif_pos ⟨hd,large⟩] at fin
  have eq := Option.some.inj fin
  rw [← eq]
  exact ⟨large,Classical.choose_spec (exists_q hd large)⟩

theorem q_spec (hd : 1 ≤ d) (hs : 2 ≤ s) : Q d s ↔ Fits s (q d) := by
  cases eq : q d with
  | none =>
    have high := C_le_B hs (by omega : 1 ≤ d+1)
    rw [(q_infinite hd).mp eq] at high
    exact iff_of_true ((Q_iff_C hd hs).mpr high) (Nat.le_refl _)
  | some k => exact (q_finite hd eq).2.2 s hs

theorem q_iff (hd : 1 ≤ d) (hs : 2 ≤ s) : Fits s (q d) ↔ C s (d+1) ≤ B d+2 :=
  (q_spec hd hs).symm.trans (Q_iff_C hd hs)

theorem q_finite_bounds (hd : 1 ≤ d) (fin : q d = some k) :
    2 ≤ k ∧ k < B d+2 := by
  obtain ⟨large,lo,valid⟩ := q_finite hd fin
  refine ⟨lo,?_⟩
  have hk := (valid k lo).mpr (Nat.le_refl _)
  have := (B_bounds hd).1
  unfold Q at hk
  apply Nat.lt_of_not_ge
  intro bad
  rw [H_auto hd (by omega), (Profile.jump hd).2.mp large] at hk
  omega

theorem p_lt_q (hd : 1 ≤ d) : Fits (p d+1) (q d) := by
  have lo := (p_spec hd).1
  have hp := ((p_spec hd).2 _ lo).mpr (Nat.le_refl _)
  have := (B_bounds hd).1
  rw [← q_spec hd (by omega)]
  unfold Q
  unfold P at hp
  have := expand lo hd (by omega : d < B d+1)
  rw [show B d+2 = B d+1+1 by omega]
  omega

theorem C_formula (hd : 1 ≤ d) (hs : 2 ≤ s) :
    C s (d+1) = B d+1 + (if s ≤ p d then 0 else 1) +
      (if s ≤ (q d).getD s then 0 else 1) := by
  have lower := C_mono (by decide : 2 ≤ 2) hs (by omega : 1 ≤ d+1)
  rw [C_two hd] at lower
  have := C_le_B hs (by omega : 1 ≤ d+1)
  have := (Profile.jump hd).1
  have := p_iff hd hs
  have fits := q_iff hd hs
  unfold Fits at fits
  split <;> split <;> omega

theorem interleave_finite (hd : 1 ≤ d) (fin : q d = some k) :
    p d ≤ p (d+1) ∧ p (d+1) ≤ k ∧ Fits k (q (d+1)) := by
  obtain ⟨large,lo,limit⟩ := q_finite hd fin
  have next : 1 ≤ d+1 := by omega
  have h0 := (p_spec hd).1
  have h1 := (p_spec next).1
  refine ⟨?_,?_,?_⟩
  · rw [p_iff next h0]
    have := (p_iff hd h0).mp (Nat.le_refl _)
    have := C_jump h0 next
    omega
  · rw [← limit _ h1,Q_iff_C hd h1]
    have := (p_iff next h1).mp (Nat.le_refl _)
    have := C_jump h1 next
    omega
  · rw [q_iff next lo]
    have := (Q_iff_C hd lo).mp ((limit k lo).mpr (Nat.le_refl _))
    have := C_jump lo next
    omega

theorem interleave_infinite (hd : 1 ≤ d) (inf : q d = none) :
    p (d+1) ≤ p d ∧ Fits (p d) (q (d+1)) := by
  have small := (q_infinite hd).mp inf
  have next : 1 ≤ d+1 := by omega
  have h0 := (p_spec hd).1
  have h1 := (p_spec next).1
  constructor
  · rw [p_iff hd h1]
    have := (p_iff next h1).mp (Nat.le_refl _)
    have := C_jump h1 next
    omega
  · rw [q_iff next h0]
    have := (p_iff hd h0).mp (Nat.le_refl _)
    have := C_jump h0 next
    omega

#print axioms p_spec
#print axioms q_spec
#print axioms p_lt_q
#print axioms q_infinite
#print axioms C_formula
#print axioms interleave_finite
#print axioms interleave_infinite

end HHW.Single
