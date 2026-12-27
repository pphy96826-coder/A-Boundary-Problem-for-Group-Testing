import Budget.ExtraDeviation

/-!
# A quartic sufficient population

The clipped tail in the lower-bound accounting avoids a requirement
that the true tail be smaller than every prescribed pool at the
last failing height. At a passing height clipping is inactive.
-/

namespace HHW.Budget.Extra.Trial

variable {t : Trial} {i : Nat} {d l j n z : Int}

private theorem score_bound (hd : 1 ≤ d) (size : 128*(d+1)^4 ≤ n)
    (amount : n=j-d+2+d*l+z) (bound : z ≤ 10*d*d*d)
    (scale : (d*(d+1)+1)*(2*l-40*(d+1)*(d+1)) ≤ d*(d+1)*j) :
    128*(d+1)^3 ≤ j := by
  apply Int.le_of_not_gt
  intro small
  have x : 0 ≤ d := by omega
  have sq := Int.mul_nonneg x x
  have tri := Int.mul_nonneg sq x
  have quad := Int.mul_nonneg tri x
  have p := Int.mul_nonneg x (by omega : 0 ≤ d+1)
  have cap : 2*l ≤ 128*(d+1)^3+40*(d+1)*(d+1) := by
    apply Int.le_of_mul_le_mul_left _ (by omega : 0 < d*(d+1)+1)
    have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt small) p
    grind
  have := Int.mul_le_mul_of_nonneg_left cap x
  grind

private theorem bounds_tail (hd : 1 ≤ d) (pos : 0 ≤ j)
    (left : (d*(d+1)+1)*(2*l-40*(d+1)*(d+1)) ≤ d*(d+1)*j)
    (right : d*(d+1)*j ≤ (d*(d+1)+1)*(2*l+40*(d+1)*(d+1))) :
    j-60*(d+1)*(d+1) ≤ 3*l ∧ 2*l ≤ j+40*(d+1)*(d+1) := by
  have p : 2 ≤ d*(d+1) :=
    Int.mul_le_mul hd (by omega : 2 ≤ d+1) (by decide) (by omega)
  have shift := Int.mul_le_mul_of_nonneg_right p pos
  constructor <;> apply Int.le_of_mul_le_mul_left _ (by omega : 0 < d*(d+1)+1) <;> grind

private theorem no_clipping (hd : 1 ≤ d) (floor : 128*(d+1)^3 ≤ j)
    (lo : j-60*(d+1)*(d+1) ≤ 3*l)
    (gap : 2*(d+1)*n+d*(d+1)-(d+1)*(d+2)*j+2*l-4 ≤ 4*d*d*d) :
    n ≤ j+d*((j-16*d-12)/2) := by
  have x : 0 ≤ d := by omega
  have sq := Int.mul_nonneg x x
  have tri := Int.mul_nonneg sq x
  have div : d*(16*d+13) ≤ (d+2)*j-2*n := by
    apply Int.le_of_mul_le_mul_left _ (by omega : 0 < d+1)
    grind
  have := Int.mul_le_mul_of_nonneg_left
    (by omega : j-16*d-13 ≤ 2*((j-16*d-12)/2)) x
  grind

theorem J_bound (hd : 1 ≤ t.d) (size : 128*(t.d+1)^4 ≤ t.n) (near : t.Near) :
    128*((t.d : Int)+1)^3 ≤ t.J := by
  have supply : (128 : Int)*((t.d : Int)+1)^4 ≤ t.n := by
    have q := Int.ofNat_le.mpr size
    rw [Int.natCast_mul,Int.natCast_pow,Int.natCast_add,Int.natCast_one] at q
    exact q
  apply score_bound (by omega) supply _ near.2 (last_scale hd near).1
  unfold Z J
  grind

private theorem score_large (hd : 1 ≤ d) (floor : 128*(d+1)^3 ≤ j) :
    256*(d+1)*(d+1) ≤ j ∧ (2 ≤ d → 384*(d+1)*(d+1) ≤ j) := by
  have sq := Int.mul_nonneg (by omega : 0 ≤ d+1) (by omega : 0 ≤ d+1)
  constructor
  · have := Int.mul_le_mul_of_nonneg_right (by omega : 2 ≤ d+1) sq
    grind
  · intro two
    have := Int.mul_le_mul_of_nonneg_right (by omega : 3 ≤ d+1) sq
    grind

private theorem margin (hd : 1 ≤ t.d) (floor : 128*((t.d : Int)+1)^3 ≤ t.J)
    (lo : t.J-60*((t.d : Int)+1)*((t.d : Int)+1) ≤ 3*t.L) :
    (t.n : Int) ≤ t.J+(t.d : Int)*t.cutoff := by
  apply no_clipping (by omega) floor lo
  have dg := (deviation_bound (Nat.le_refl t.d)).2
  rw [deviation,top] at dg
  unfold J at *
  grind

private theorem base (hd : 1 ≤ d) (floor : 256*(d+1)*(d+1) ≤ j)
    (lo : j-60*(d+1)*(d+1) ≤ 3*l) :
    5*d+6 ≤ j ∧ 4 ≤ l ∧ 4 ≤ (j-16*d-12)/2 := by
  have sq := Int.mul_nonneg (by omega : 0 ≤ d) (by omega : 0 ≤ d)
  have lead : 256*(d*d)+512*d+256 ≤ j := by grind
  have tail : j-60*(d*d)-120*d-60 ≤ 3*l := by grind
  omega

theorem ample (hd : 1 ≤ t.d) (size : 128*(t.d+1)^4 ≤ t.n)
    (near : t.Near) : t.Wide := by
  have floor := J_bound hd size near
  obtain ⟨main,other⟩ := score_large (by omega) floor
  have sq := Int.mul_nonneg (by omega : 0 ≤ (t.d : Int)) (by omega : 0 ≤ (t.d : Int))
  have high : 256*((t.d : Int)*t.d)+512*(t.d : Int)+256 ≤ t.J := by grind
  obtain ⟨left,right⟩ := last_scale hd near
  have limits := bounds_tail (by omega) (by omega : 0 ≤ t.J) left right
  obtain ⟨score,last,enough⟩ := base (by omega) main limits.1
  have low : t.J-60*((t.d : Int)*t.d)-120*(t.d : Int)-60 ≤ 3*t.L := by grind
  have upper : 2*t.L ≤ t.J+40*((t.d : Int)*t.d)+80*(t.d : Int)+40 := by grind
  have drop (i : Nat) (hi : 1 ≤ i) (id : i ≤ t.d) :
      32*((t.d : Int)*t.d)+64*(t.d : Int)+32 ≤ t.J-t.K i := by
    have := (size_range hi id (by omega : 0 ≤ t.L)).2.1
    omega
  refine ⟨score,last,by unfold clipL cutoff; omega,margin hd floor limits.1,?_,?_,?_,?_,?_⟩
  · intro i hi id
    have := (size_range hi id (by omega : 0 ≤ t.L)).1
    unfold clipL cutoff
    omega
  · intro i hi id
    have := drop i hi id
    omega
  · intro i hi id
    have gap := drop i hi id
    have g := G_bound i
    have cmp := Int.mul_le_mul (by omega : (i : Int) ≤ t.d) (by omega : (i : Int) ≤ t.d)
      (by omega) (by omega)
    have mul := Int.mul_le_mul_of_nonneg_right
      (by omega : 1 ≤ (i : Int)) (by omega : 0 ≤ t.J-t.K i+3)
    rw [Int.one_mul] at mul
    have := (t.floor hi).1
    have eq : 3*(t.d : Int)*((t.d : Int)+1) = 3*((t.d : Int)*t.d)+3*(t.d : Int) := by grind
    omega
  · intro i hi id
    have sizes := size_range hi id (by omega : 0 ≤ t.L)
    have div := (t.floor hi).2
    have cap : t.B ≤ (i : Int)*(t.K i-3) := by
      unfold B
      by_cases one : i=1
      · have := sizes.2.2.2 one
        rw [show (i : Int)=1 by omega,Int.one_mul]
        omega
      have mul := Int.mul_le_mul_of_nonneg_right
        (by omega : 2 ≤ (i : Int)) (by omega : 0 ≤ t.K i-3)
      omega
    have eq : (i : Int)*(t.J-t.K i+4)+(i : Int)*(t.K i-3) = (i : Int)*(t.J+1) := by grind
    omega
  · intro i hi id
    have lg := other (by omega)
    have lead : 384*((t.d : Int)*t.d)+768*(t.d : Int)+384 ≤ t.J := by grind
    have := (size_range (by omega : 1 ≤ i) id (by omega : 0 ≤ t.L)).2.2.1 hi
    unfold B
    omega

#print axioms ample

end HHW.Budget.Extra.Trial
