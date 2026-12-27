import Budget.ExtraCrossing

/-!
# Integral bounds for the recurrence

The deviation D_i accumulates only the division errors. In particular
its magnitude is bounded independently of the population. All scales
are integral, including the bounds for twice the prescribed pool size.
-/

namespace HHW.Budget.Extra.Trial

variable {t : Trial} {i : Nat}

noncomputable def deviation (t : Trial) (i : Nat) : Int :=
  2*((i : Int)+1)*t.Y i-4+2*t.L-(i : Int)*((i : Int)+1)*(t.J+5)

theorem err_bound (t : Trial) (hi : 1 ≤ i) :
    -(2*(i : Int)*i) ≤ t.err i ∧ t.err i ≤ 2*(i : Int)*i := by
  have sq := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ (i : Int)) (by omega : 0 ≤ (i : Int))
  rw [Int.one_mul] at sq
  have r := t.bounds hi
  have g := G_bound i
  rw [err,Int.mul_assoc]
  omega

theorem difference (hi : 1 ≤ i) (id : i ≤ t.d) :
    t.deviation i=t.deviation (i-1)-2*t.err i := by
  have ex := telescope hi id
  rw [deviation,deviation,show ((i-1 : Nat) : Int)=(i : Int)-1 by omega]
  grind

theorem deviation_bound (id : i ≤ t.d) :
    -(4*(i : Int)*i*i) ≤ t.deviation i ∧ t.deviation i ≤ 4*(i : Int)*i*i := by
  induction i with
  | zero => simp [deviation,L]; omega
  | succ i ih =>
    have old := ih (by omega)
    have e := t.err_bound (by omega : 1 ≤ i+1)
    have cap : 4*(i : Int)*i*i+2*(2*((i+1 : Nat) : Int)*(i+1 : Nat)) ≤
        4*((i+1 : Nat) : Int)*(i+1 : Nat)*(i+1 : Nat) := by
      have nn := Int.mul_nonneg (by omega : 0 ≤ (i : Int)) (by omega : 0 ≤ (i : Int))
      rw [Int.natCast_add,Int.natCast_one]
      grind
    rw [difference (by omega) id,Nat.add_sub_cancel]
    omega

private theorem priced (t : Trial) (i : Nat) :
    ((i : Int)*((i : Int)+1))*(2*t.K i-t.J) =
      2*t.L+(i : Int)*((i : Int)+1)-4-t.deviation i-2*((i : Int)+1)*t.err i := by
  have eq := t.identity i
  rw [deviation]
  grind

theorem size_scale (hi : 1 ≤ i) (id : i ≤ t.d) :
    let x := (i : Int)
    let p := x*(x+1)
    2*t.L-12*x*p ≤ p*(2*t.K i-t.J) ∧ p*(2*t.K i-t.J) ≤ 2*t.L+12*x*p := by
  dsimp only
  rw [priced]
  have err := t.err_bound hi
  have low := Int.mul_le_mul_of_nonneg_left err.1 (by omega : 0 ≤ 2*((i : Int)+1))
  have high := Int.mul_le_mul_of_nonneg_left err.2 (by omega : 0 ≤ 2*((i : Int)+1))
  have dev := deviation_bound id
  have square := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (i : Int)) (by omega : 0 ≤ (i : Int))
  rw [Int.mul_one] at square
  have cube := Int.mul_nonneg (by omega : 0 ≤ (i : Int)*(i : Int)) (by omega : 0 ≤ (i : Int))
  grind

theorem size_range (hi : 1 ≤ i) (id : i ≤ t.d) (pos : 0 ≤ t.L) :
    t.J-12*(t.d : Int) ≤ 2*t.K i ∧ 2*t.K i ≤ t.J+t.L+12*(t.d : Int) ∧
    (2 ≤ i → 6*t.K i ≤ 3*t.J+t.L+36*(t.d : Int)) ∧
    (i=1 → t.J+t.L-12 ≤ 2*t.K i) := by
  let p := (i : Int)*((i : Int)+1)
  have pp : 2 ≤ p := by
    unfold p
    exact Int.mul_le_mul (by omega : 1 ≤ (i : Int)) (by omega : 2 ≤ (i : Int)+1)
      (by decide) (by omega)
  have big := Int.mul_le_mul_of_nonneg_right pp pos
  have inc := Int.mul_le_mul_of_nonneg_right (by omega : (i : Int) ≤ t.d) (by omega : 0 ≤ p)
  have b := size_scale hi id
  dsimp only at b
  refine ⟨Int.le_of_mul_le_mul_left ?_ (by omega : 0 < p),
    Int.le_of_mul_le_mul_left ?_ (by omega : 0 < p),?_,?_⟩
  · unfold p at *
    grind
  · unfold p at *
    grind
  · intro rest
    have p6 : 6 ≤ p := by
      unfold p
      exact Int.mul_le_mul (by omega : 2 ≤ (i : Int)) (by omega : 3 ≤ (i : Int)+1)
        (by decide) (by omega)
    have strong := Int.mul_le_mul_of_nonneg_right p6 pos
    apply Int.le_of_mul_le_mul_left _ (by omega : 0 < p)
    unfold p at *
    grind
  · intro one
    subst i
    simp only [Int.natCast_one,Int.one_mul,Int.mul_one] at b
    omega

private theorem endpoint (t : Trial) :
    t.deviation t.d = 2*((t.d : Int)+1)*t.Z +
      (2*((t.d : Int)*((t.d : Int)+1)+1)*t.L -
       (t.d : Int)*((t.d : Int)+1)*t.J) + 3*(t.d : Int)-(t.d : Int)*t.d := by
  rw [deviation,top,Z]
  grind

theorem last_scale (hd : 1 ≤ t.d) (near : t.Near) :
    let d := (t.d : Int)
    let m := d*(d+1)+1
    let a := d+1
    m*(2*t.L-40*a*a) ≤ d*(d+1)*t.J ∧ d*(d+1)*t.J ≤ m*(2*t.L+40*a*a) := by
  have dev := deviation_bound (Nat.le_refl t.d)
  rw [endpoint] at dev
  have low := Int.mul_le_mul_of_nonneg_left near.1 (by omega : 0 ≤ 2*((t.d : Int)+1))
  have high := Int.mul_le_mul_of_nonneg_left near.2 (by omega : 0 ≤ 2*((t.d : Int)+1))
  have x : 0 ≤ (t.d : Int) := by omega
  have sq := Int.mul_nonneg x x
  have tri := Int.mul_nonneg sq x
  have quad := Int.mul_nonneg tri x
  dsimp only
  grind

end HHW.Budget.Extra.Trial
