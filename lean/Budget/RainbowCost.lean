import Budget.RainbowCostBase

/-!
# The two-part supporting-line gap and ordinary sizes

The strict size estimate uses the extra unit in c(−t) ≥ t+1 for t ≥ 2.
It handles both the exceptional remainder in (4) and small q directly.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

open Stability (offset offset_formula)
open Group (tri)

variable {q ρ a m w D₀ ε Eₘ γ σ t u : Nat} {us : List Nat}

theorem S_step (t : Nat) : S (t+1) 2 = S t 2 + t/2 := by
  rw [← Balance.halved,← Balance.halved,show (t+1+1)/2=t/2+1 by omega,tri]
  omega

theorem S_pair_step (t : Nat) : S (t+2) 2 = S t 2 + t := by
  rw [S_step,S_step]
  omega

theorem U_mul (q : Nat) : U q = q/2*((q+1)/2) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    unfold U at *
    rw [S_step (q+1),ih,show (q.succ+1)/2=q/2+1 by omega,
      Nat.mul_succ,Nat.mul_comm (q.succ/2)]

theorem square_quarter (q : Nat) : q/2*((q+1)/2) = q*q/4 := by
  obtain ⟨k,h⟩ : ∃ k, q=2*k ∨ q=2*k+1 := ⟨q/2,by omega⟩
  rcases h with rfl | rfl
  · rw [show 2*k/2=k by omega,show (2*k+1)/2=k by omega,
      Nat.mul_assoc 2 k (2*k),Nat.mul_left_comm k 2]
    omega
  · rw [show (2*k+1)/2=k by omega,show (2*k+1+1)/2=k+1 by omega,
      Nat.mul_succ, Nat.add_mul, Nat.one_mul, Nat.mul_succ, Nat.mul_assoc 2 k (2*k),
      Nat.mul_left_comm k 2]
    omega

theorem U_eq (q : Nat) : U q = q*q/4 :=
  (U_mul q).trans (square_quarter q)

/-- A missing pivot in the localized packing already exceeds (2).
    The exceptional first remainder at q = 2 was excluded by omission. -/
theorem localized_strict (hq : 2 ≤ q) (hr : ρ ≤ 1) (special : q=2 → ρ=0) :
    2*(U q+ρ) < q*(q-1)+2 := by
  by_cases eq : q=2
  · rw [special eq,eq]
    decide
  have sq := Nat.mul_le_mul_left q (show 3 ≤ q by omega)
  have cut : q*(q-1)+q=q*q := by
    rw [← Nat.mul_succ,show (q-1).succ=q by omega]
  rw [U_eq]
  omega

theorem J_eq (q t : Nat) : 2*t*q + J q t = 2*S t 2 + 2*(q*(q+1)) := by
  have lb := S_support (by decide : 1 ≤ 2) t q
  rw [Nat.mul_assoc 2 q] at lb
  exact Nat.add_sub_of_le lb

theorem J_step (q t : Nat) : J q (t+1) + 2*q = J q t + 2*(t/2) := by
  have left := J_eq q t
  have right := J_eq q (t+1)
  rw [S_step,Nat.mul_succ 2 t,Nat.add_mul] at right
  omega

theorem J_anti (hq : 2 ≤ q) (lo : t ≤ u) (hi : u ≤ q+3) : J q u ≤ J q t := by
  induction u with
  | zero => rw [show t=0 by omega]; exact Nat.le_refl _
  | succ u ih =>
    by_cases eq : t=u+1
    · rw [eq]; exact Nat.le_refl _
    have prev := ih (by omega) (by omega)
    have step := J_step q u
    omega

theorem J_one (q : Nat) : J q (q+1) = 2*U q := by
  have eq := J_eq q (q+1)
  rw [Nat.mul_assoc 2 (q+1),Nat.mul_comm (q+1) q] at eq
  unfold U
  omega

theorem J_two (q : Nat) : J q (q+2) + 2*(q/2) = 2*U q := by
  have eq := J_step q (q+1)
  rw [J_one,show q+1+1=q+2 by omega] at eq
  omega

theorem J_three (q : Nat) : J q (q+3) + 2*q = 2*U q+2 := by
  have one := J_two q
  have two := J_step q (q+2)
  rw [show q+2+1=q+3 by omega] at two
  omega

theorem J_strict (hq : 2 ≤ q) (lo : t < q+1) : 2*U q < J q t := by
  have step := J_step q t
  have bound := J_anti hq (t:=t+1) (u:=q+1) (by omega) (by omega)
  rw [J_one] at bound
  omega

theorem penalty_sum (q : Nat) (us : List Nat) :
    2*(us.length*q) ≤ 2*us.sum+(us.map (fun u => offset u q)).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h := (offset_formula u q).2.1
    rw [List.length_cons,Nat.succ_mul us.length q,List.sum_cons,List.map_cons,List.sum_cons]
    omega

theorem penalty_mem (q : Nat) (hu : u ∈ us) :
    offset u q ≤ (us.map (fun v => offset v q)).sum := by
  induction us with
  | nil => contradiction
  | cons v us ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hu with rfl | mem
    · omega
    have := ih mem
    omega

/-- A deficit of at least two costs at least one unit beyond the deficit. -/
theorem offset_extra (h : u+2 ≤ q) : 2*q+2 ≤ 2*u+offset u q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have cost := (offset_formula u (u+2+k)).1
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_comm k u,
    Nat.mul_comm _ 2] at cost
  omega

namespace Cost

variable (c : Cost q ρ a m w D₀ ε Eₘ γ σ us)
include c

theorem floor : 2*U q+2 ≤ Eₘ+2*q := by
  have le := J_anti c.hq (t:=m+w) (u:=q+3) (by have := c.hm; have := c.hw; omega) (by omega)
  have e := J_three q
  have h := c.merged
  omega

theorem zero : a=0 := by
  have lo := c.floor
  have hi := c.cap
  have hr := c.hr
  by_cases pos : 1 ≤ a
  · have mul := Nat.mul_le_mul_right q (show 2 ≤ 2*a by omega)
    omega
  omega

theorem rare_bound (r : ρ=1) : 2*(m+w) ≤ 2*q+D₀ := by
  have h := penalty_sum q us
  rw [← c.penalty] at h
  have eq := c.rare r
  rw [c.zero] at eq
  omega

theorem large : q+2 ≤ m+w := by
  have hi := c.cap
  have low := c.merged
  have hr := c.hr
  by_cases small : m+w < q+1
  · have lt := J_strict c.hq small
    omega
  by_cases eq : m+w=q+1
  · rw [eq,J_one] at low
    have pos := c.rare_bound (by omega)
    omega
  omega

theorem rare_penalty (r : ρ=1) : 4 ≤ D₀ := by
  have big := c.large
  have pos := c.rare_bound r
  omega

theorem strict_even : Eₘ+2 ≤ 2*U q := by
  have hi := c.cap
  have hr := c.hr
  by_cases r : ρ=1
  · have pos := c.rare_penalty r
    omega
  omega

theorem strict : Eₘ < 2*U q := by
  have := c.strict_even
  omega

theorem deficit (u : Nat) (hu : u ∈ us) : 2*q+2*ρ ≤ 2*u+D₀ := by
  have mem := penalty_mem q hu
  rw [← c.penalty] at mem
  have hr := c.hr
  by_cases r : ρ=1
  · have pos := c.rare_penalty r
    by_cases short : u+2 ≤ q
    · have extra := offset_extra short
      omega
    omega
  have basic := (offset_formula u q).2.1
  omega

/-- Even the smallest augmented ordinary class has at least two vertices.
    In particular, not all its marked vertices can have excess charge. -/
theorem ordinary (u : Nat) (hu : u ∈ us) : ε+1 < u := by
  have lo := c.floor
  have hi := c.cap
  have h := c.deficit u hu
  omega

end Cost

end HHW.ExactPairs.Rainbow.Terminal
