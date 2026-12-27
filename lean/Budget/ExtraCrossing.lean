import Budget.ExtraTrial

/-!
# The first passing trial

The trial function Z increases with height. Its one-step change at
the crossing and the value at the preceding integer are bounded
using the change of the remainders.
-/

namespace HHW.Budget.Extra.Trial

open Equal

variable {d n h i : Nat} {t u : Trial}

theorem descend_all {P : Nat → Prop} (top : P d)
    (down : ∀ i, 1 ≤ i → i ≤ d → P i → P (i-1)) (i : Nat) (le : i ≤ d) : P i := by
  induction eq : d-i generalizing i with
  | zero => rwa [show i=d by omega]
  | succ k ih =>
    have prev := ih (i+1) (by omega) (by omega)
    simpa using down (i+1) (by omega) (by omega) prev

theorem G_bound (i : Nat) : 0 ≤ G i ∧ G i ≤ (i : Int)*i := by
  have := total_bound i
  have bound : total gamma i ≤ i*i := by omega
  unfold G
  have cast := Int.ofNat_le.mpr bound
  rw [Int.natCast_mul] at cast
  omega

theorem Y_mono (cnt : t.d=u.d) (num : t.n=u.n) (le : t.h ≤ u.h)
    (i : Nat) (id : i ≤ t.d) : t.Y i ≤ u.Y i := by
  apply descend_all (d := t.d) (P := fun i => t.Y i ≤ u.Y i) _ _ i id
  · rw [top,cnt,top]
    omega
  · intro k pos upper old
    have cmp : u.J ≤ t.J := by unfold J; omega
    have size : u.K k ≤ t.K k := by
      apply Int.le_of_not_gt
      intro neg
      have mul := Int.mul_le_mul_of_nonneg_left
        (by omega : u.J-u.K k+4 ≤ t.J-t.K k+3) (by omega : 0 ≤ (k : Int))
      have := (t.floor pos).1
      have := (u.floor pos).2
      omega
    rw [step pos upper,step pos (by omega : k ≤ u.d)]
    omega

theorem Z_mono (cnt : t.d=u.d) (num : t.n=u.n) (le : t.h ≤ u.h) :
    t.Z+2*(u.h : Int) ≤ u.Z+2*(t.h : Int) := by
  have y := Y_mono cnt num le 0 (Nat.zero_le _)
  have small : u.L ≤ t.L := by unfold L; omega
  have bound := Int.mul_le_mul_of_nonneg_left small (by omega : 0 ≤ (t.d : Int))
  unfold Z
  rw [←cnt]
  omega

theorem pass_mono (cnt : t.d=u.d) (num : t.n=u.n) (le : t.h ≤ u.h) (yes : t.Pass) : u.Pass := by
  have := Z_mono cnt num le
  unfold Pass at *
  omega

theorem root_bad (hd : 1 ≤ d) (room : d*d ≤ n) : ¬ (Trial.mk d n 0).Pass := by
  let t := Trial.mk d n 0
  have cnt : t.d=d := rfl
  have num : t.n=n := rfl
  have ht : t.h=0 := rfl
  have low : t.Y 0 ≤ 0 := by
    apply descend_all (d := t.d) (P := fun i => t.Y i ≤ 0) _ _ 0 (Nat.zero_le _)
    · rw [top,ht]
      omega
    intro k hk le old
    have div := (t.floor hk).1
    have g := G_bound k
    have sq := Int.ofNat_le.mpr (Nat.le_trans
      (Nat.mul_le_mul (by omega : k ≤ d) (by omega : k ≤ d)) room)
    rw [Int.natCast_mul] at sq
    have lg : 0 ≤ t.K k := by
      apply Int.le_of_not_gt
      intro neg
      have scaled := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ (k : Int))
        (by unfold J; omega : 0 ≤ t.J-t.K k+3)
      rw [Int.one_mul] at scaled
      unfold J at div scaled
      omega
    rw [step hk le]
    omega
  have nonneg : 0 ≤ t.L := by unfold L; omega
  have pos := Int.mul_nonneg (by omega : 0 ≤ (t.d : Int)) nonneg
  change ¬t.Pass
  unfold Pass Z
  omega

private theorem before_first (yes : (Trial.mk d n h).Pass) :
    ∃ k, (Trial.mk d n k).Pass ∧ (k=0 ∨ ¬(Trial.mk d n (k-1)).Pass) := by
  induction h with
  | zero => exact ⟨_,yes,.inl rfl⟩
  | succ h ih =>
    by_cases earlier : (Trial.mk d n h).Pass
    · exact ih earlier
    exact ⟨_,yes,.inr earlier⟩

theorem first_pass (hd : 1 ≤ d) (room : d*d ≤ n) :
    ∃ k, 1 ≤ k ∧ (Trial.mk d n k).Pass ∧ ¬(Trial.mk d n (k-1)).Pass := by
  let start := Trial.mk d n 0
  let h := ((d : Int)-start.Z).toNat
  let after := Trial.mk d n h
  have le := Z_mono (t := start) (u := after) rfl rfl (Nat.zero_le h)
  have yes : after.Pass := by
    change start.Z+2*(h : Int) ≤ after.Z+2*(0 : Int) at le
    change (d : Int)-1 ≤ after.Z
    unfold h at le
    omega
  obtain ⟨k,pass,zero⟩ := before_first yes
  have pos : 1 ≤ k := by
    cases k with
    | zero => exact False.elim (root_bad hd room pass)
    | succ k => omega
  exact ⟨_,pos,pass,zero.resolve_left (by omega)⟩

private theorem Y_jump (cnt : t.d=u.d) (num : t.n=u.n) (next : t.h+1=u.h) :
    u.Y 0-t.Y 0 ≤ 2*((t.d : Int)+1)*((t.d : Int)+1) := by
  let P := fun i : Nat => ((i : Int)+1)*(u.Y i-t.Y i)+2*i*((i : Int)+1) ≤
    2*((t.d : Int)+1)*((t.d : Int)+1)
  have all : ∀ i, i ≤ t.d → P i := by
    apply descend_all
    · unfold P
      rw [top,cnt,top,←next,Int.natCast_add,Int.natCast_one]
      grind
    · intro k pos le ih
      have jump : t.J=u.J+2 := by unfold J; omega
      have r := t.bounds pos
      have r' := u.bounds pos
      have below : u.err k ≤ t.err k+(k : Int) := by unfold err; omega
      have x := telescope pos le
      have y := telescope pos (by omega : k ≤ u.d)
      have pred : ((k-1 : Nat) : Int)=(k : Int)-1 := by omega
      have eq : (((k-1 : Nat) : Int)+1)*(u.Y (k-1)-t.Y (k-1))+
          2*((k-1 : Nat) : Int)*(((k-1 : Nat) : Int)+1) =
          ((k : Int)+1)*(u.Y k-t.Y k)+2*(k : Int)*((k : Int)+1) +
          u.err k-t.err k-2*(k : Int) := by
        rw [pred]
        grind
      unfold P at ih ⊢
      rw [eq]
      omega
  simpa [P] using all 0 (Nat.zero_le _)

def Near (t : Trial) : Prop :=
  -10*(t.d : Int)*t.d*t.d ≤ t.Z ∧ t.Z ≤ 10*(t.d : Int)*t.d*t.d

private theorem range (d : Int) (hd : 1 ≤ d) :
    2+2*d*(d+1)*(d+1) ≤ 10*d*d*d ∧ d+2*d*(d+1)*(d+1) ≤ 10*d*d*d := by
  have sq := Int.mul_le_mul_of_nonneg_left hd (by omega : 0 ≤ d)
  have cube := Int.mul_le_mul_of_nonneg_left sq (by omega : 0 ≤ d)
  have eq : 2*d*(d+1)*(d+1) = 2*(d*(d*d))+4*(d*d)+2*d := by grind
  have eq' : 10*d*d*d=10*(d*(d*d)) := by grind
  rw [Int.mul_one] at sq
  rw [Int.mul_one] at cube
  omega

theorem near_pair (hd : 1 ≤ t.d) (cnt : t.d=u.d) (num : t.n=u.n)
    (next : t.h+1=u.h) (no : ¬t.Pass) (yes : u.Pass) : t.Near ∧ u.Near := by
  have mul := Int.mul_le_mul_of_nonneg_left (Y_jump cnt num next) (by omega : 0 ≤ (t.d : Int))
  have eq : u.Z-t.Z=2+(t.d : Int)*(u.Y 0-t.Y 0) := by
    unfold Z L
    rw [←cnt,←next,Int.natCast_add,Int.natCast_one]
    grind
  have scale : (t.d : Int)*(2*((t.d : Int)+1)*((t.d : Int)+1)) =
      2*(t.d : Int)*((t.d : Int)+1)*((t.d : Int)+1) := by grind
  have bd := range t.d (by omega)
  unfold Pass at no yes
  unfold Near
  rw [←cnt]
  have neg : -10*(t.d : Int)*t.d*t.d = -(10*(t.d : Int)*t.d*t.d) := by grind
  omega

end HHW.Budget.Extra.Trial
