import Budget.ExtraExact

/-!
# Small defective counts

For one and two defectives the criterion becomes a single affine
inequality. For three defectives there is a one-test correction
on exactly one residue class modulo 62.
-/

namespace HHW.Budget.Extra

open Equal Trial

variable {d n h k i : Nat} {t : Trial}

private theorem initial_zero (i : Nat) (small : i ≤ 8) : G i=0 := by
  rw [G,(zero_through_eight small).1]
  rfl

private theorem row_one (id : 1 ≤ t.d) :
    t.K 1=t.J+5-t.Y 1 ∧ t.Y 0=t.Y 1-2-t.K 1 := by
  have f := t.floor (by decide : 1 ≤ 1)
  rw [initial_zero 1 (by decide),Int.natCast_one,Int.one_mul,Int.one_mul] at f
  exact ⟨by omega,step (by decide : 1 ≤ 1) id⟩

private theorem row_two (id : 2 ≤ t.d) :
    2*(t.J-t.K 2+3) ≤ t.Y 2-2 ∧ t.Y 2-2 < 2*(t.J-t.K 2+4) ∧
    t.Y 1=t.Y 2-2-t.K 2 := by
  have f := t.floor (by decide : 1 ≤ 2)
  rw [initial_zero 2 (by decide),show ((2 : Nat) : Int)=2 from rfl] at f
  exact ⟨by omega,by omega,step (by decide : 1 ≤ 2) id⟩

private theorem row_three (id : 3 ≤ t.d) :
    3*(t.J-t.K 3+3) ≤ t.Y 3-2 ∧ t.Y 3-2 < 3*(t.J-t.K 3+4) ∧
    t.Y 2=t.Y 3-2-t.K 3 := by
  have f := t.floor (by decide : 1 ≤ 3)
  rw [initial_zero 3 (by decide),show ((3 : Nat) : Int)=3 from rfl] at f
  exact ⟨by omega,by omega,step (by decide : 1 ≤ 3) id⟩

theorem one_pass (eq : t.d=1) : t.Pass ↔ t.n+16 ≤ 8*t.h := by
  have row := row_one (by omega : 1 ≤ t.d)
  have top := t.top
  unfold J at row
  unfold Pass Z L
  rw [eq] at row top ⊢
  omega

theorem two_pass (eq : t.d=2) : t.Pass ↔ 3*t.n+43 ≤ 13*t.h := by
  have one := row_one (by omega : 1 ≤ t.d)
  have two := row_two (by omega : 2 ≤ t.d)
  have top := t.top
  unfold J at one two
  unfold Pass Z L
  rw [eq] at one two top ⊢
  omega

theorem three_pass (eq : t.d=3) :
    t.Pass ↔ 9*t.n+145+(if t.n%62=1 then 2 else 0) ≤ 31*t.h := by
  have one := row_one (by omega : 1 ≤ t.d)
  have two := row_two (by omega : 2 ≤ t.d)
  have three := row_three (by omega : 3 ≤ t.d)
  have top := t.top
  unfold J at one two three
  unfold Pass Z L
  rw [eq] at one two three top ⊢
  let r := t.Y 3-2-3*((t.n : Int)+9-2*(t.h : Int)-t.K 3+3)
  let s := t.Y 2-2-2*((t.n : Int)+9-2*(t.h : Int)-t.K 2+3)
  have a : r=0 ∨ r=1 ∨ r=2 := by unfold r; omega
  have b : s=0 ∨ s=1 := by unfold s; omega
  unfold r at a
  unfold s at b
  rcases a with a|a|a <;> rcases b with b|b <;> split <;> omega

private theorem one_wide (eq : t.d=1) (size : 139 ≤ t.n)
    (low : t.n+8 ≤ 8*t.h) (high : 8*t.h ≤ t.n+23) : t.Wide := by
  have one := row_one (by omega : 1 ≤ t.d)
  have top := t.top
  unfold J at one
  rw [eq] at one top
  constructor
  · unfold J; rw [eq]; omega
  · unfold L; omega
  · unfold clipL cutoff J L; rw [eq]; omega
  · unfold cutoff J; rw [eq]; omega
  all_goals
    intro i hi id
    obtain rfl : i=1 := by omega
    simp only [clipL,cutoff,Trial.B,J,L,eq,initial_zero 1 (by decide),Int.natCast_one,Int.one_mul]
    omega

private theorem two_wide (eq : t.d=2) (size : 624 ≤ t.n)
    (low : 3*t.n+30 ≤ 13*t.h) (high : 13*t.h ≤ 3*t.n+55) : t.Wide := by
  have one := row_one (by omega : 1 ≤ t.d)
  have two := row_two (by omega : 2 ≤ t.d)
  have top := t.top
  unfold J at one two
  rw [eq] at one two top
  constructor
  · unfold J; rw [eq]; omega
  · unfold L; omega
  · unfold clipL cutoff J L; rw [eq]; omega
  · unfold cutoff J; rw [eq]; omega
  all_goals
    intro i hi id
    have sm := initial_zero i (by omega)
    try rw [sm]
    rcases (by omega : i=1 ∨ i=2) with rfl | rfl <;>
      simp only [clipL,cutoff,Trial.B,J,L,eq,Int.natCast_one,Int.one_mul,show ((2 : Nat) : Int)=2 from rfl] <;>
      omega

private theorem three_wide (eq : t.d=3) (size : 1993 ≤ t.n)
    (low : 9*t.n+114 ≤ 31*t.h) (high : 31*t.h ≤ 9*t.n+177) : t.Wide := by
  have one := row_one (by omega : 1 ≤ t.d)
  have two := row_two (by omega : 2 ≤ t.d)
  have three := row_three (by omega : 3 ≤ t.d)
  have top := t.top
  unfold J at one two three
  rw [eq] at one two three top
  constructor
  · unfold J; rw [eq]; omega
  · unfold L; omega
  · unfold clipL cutoff J L; rw [eq]; omega
  · unfold cutoff J; rw [eq]; omega
  all_goals
    intro i hi id
    have sm := initial_zero i (by omega)
    try rw [sm]
    rcases (by omega : i=1 ∨ i=2 ∨ i=3) with rfl | rfl | rfl <;>
      simp only [clipL,cutoff,Trial.B,J,L,eq,Int.natCast_one,Int.one_mul,show ((2 : Nat) : Int)=2 from rfl,
        show ((3 : Nat) : Int)=3 from rfl] <;>
      omega

private theorem bracket (yes : (Trial.mk d n k).Pass)
    (no : ¬(Trial.mk d n (k-1)).Pass)
    (first : (Trial.mk d n k).Wide)
    (prev : (Trial.mk d n (k-1)).Wide) :
    Solvable (d+1) n d h ↔ k ≤ h := by
  refine ⟨?_,(trial_upper first yes).lift⟩
  intro t
  exact Nat.le_of_not_gt fun bad => no (trial_lower prev (t.lift (by simp; omega)))

theorem one_iff (size : 139 ≤ n) : Solvable 2 n 1 h ↔ n+16 ≤ 8*h := by
  let k := (n+23)/8
  have hi : n+16 ≤ 8*k := by unfold k; omega
  have lo : 8*k ≤ n+23 := by unfold k; omega
  have first := one_wide (t := ⟨1,n,k⟩) rfl size (by simp; omega) lo
  have prev := one_wide (t := ⟨1,n,k-1⟩) rfl size (by simp; omega) (by simp; omega)
  have yes := (one_pass (t := ⟨1,n,k⟩) rfl).mpr hi
  have no : ¬(Trial.mk 1 n (k-1)).Pass := mt (one_pass rfl).mp (by simp; omega)
  exact (bracket (h := h) yes no first prev).trans (by unfold k; omega)

theorem two_iff (size : 624 ≤ n) : Solvable 3 n 2 h ↔ 3*n+43 ≤ 13*h := by
  let k := (3*n+55)/13
  have hi : 3*n+43 ≤ 13*k := by unfold k; omega
  have lo : 13*k ≤ 3*n+55 := by unfold k; omega
  have first := two_wide (t := ⟨2,n,k⟩) rfl size (by simp; omega) lo
  have prev := two_wide (t := ⟨2,n,k-1⟩) rfl size (by simp; omega) (by simp; omega)
  have yes := (two_pass (t := ⟨2,n,k⟩) rfl).mpr hi
  have no : ¬(Trial.mk 2 n (k-1)).Pass := mt (two_pass rfl).mp (by simp; omega)
  exact (bracket (h := h) yes no first prev).trans (by unfold k; omega)

theorem three_iff (size : 1993 ≤ n) :
    Solvable 4 n 3 h ↔ 9*n+145+(if n%62=1 then 2 else 0) ≤ 31*h := by
  let c := if n%62=1 then 2 else 0
  let k := (9*n+175+c)/31
  have width : c ≤ 2 := by unfold c; split <;> omega
  have hi : 9*n+145+c ≤ 31*k := by unfold k; omega
  have lo : 31*k ≤ 9*n+175+c := by unfold k; omega
  have first := three_wide (t := ⟨3,n,k⟩) rfl size (by simp; omega) (by simp; omega)
  have prev := three_wide (t := ⟨3,n,k-1⟩) rfl size (by simp; omega) (by simp; omega)
  have yes := (three_pass (t := ⟨3,n,k⟩) rfl).mpr hi
  have no : ¬(Trial.mk 3 n (k-1)).Pass := by
    apply mt (three_pass rfl).mp
    change ¬ 9*n+145+c ≤ 31*(k-1)
    omega
  exact (bracket (h := h) yes no first prev).trans (by
    change k ≤ h ↔ 9*n+145+c ≤ 31*h
    unfold k
    omega)

#print axioms one_iff
#print axioms two_iff
#print axioms three_iff

end HHW.Budget.Extra
