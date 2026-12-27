import Budget.Equal

/-!
# Integer recurrence for a trial height

The score J is unchanged along successive large positive answers.
The value Y counts twice the current number of remaining tests
minus the total size of the marks. Integer division in K rounds down.
-/

namespace HHW.Budget.Extra

open Equal

structure Trial where
  d : Nat
  n : Nat
  h : Nat

namespace Trial

variable {t : Trial} {i k r : Nat} {j y : Int}

noncomputable def G (i : Nat) : Int := total gamma i

def J (t : Trial) : Int := (t.n : Int)+3*(t.d : Int)-2*(t.h : Int)

private noncomputable def askSize (j : Int) (i : Nat) (y : Int) : Int :=
  j+3-(y+G i-2)/(i : Int)

private noncomputable def descend (j : Int) : Nat → Int → Nat → Int
  | 0,y,_ => y
  | r+1,y,k => if r+1 ≤ k then y else descend j r (y-2-askSize j (r+1) y) k

noncomputable def Y (t : Trial) : Nat → Int := descend t.J t.d (2*(t.h : Int))
noncomputable def K (t : Trial) (i : Nat) : Int := askSize t.J i (t.Y i)
noncomputable def L (t : Trial) : Int := 2-t.Y 0
noncomputable def Z (t : Trial) : Int := 2*(t.h : Int)-2*(t.d : Int)-2-(t.d : Int)*t.L
noncomputable def rem (t : Trial) (i : Nat) : Int := (t.Y i+G i-2)%(i : Int)
noncomputable def err (t : Trial) (i : Nat) : Int := G i-2-t.rem i
def cutoff (t : Trial) : Int := (t.J-16*(t.d : Int)-12)/2

/-- Using a lower tail parameter for intermediate accounting keeps
    all capacity increments nonnegative even just below the crossing. -/
noncomputable def clipL (t : Trial) : Int := min t.L t.cutoff

noncomputable def credit (t : Trial) (i : Nat) : Int :=
  2*(t.h : Int)-t.Y i-((t.d : Int)-i)*(t.clipL+3)

def B (t : Trial) : Int := 3*t.J/5

def Pass (t : Trial) : Prop := (t.d : Int)-1 ≤ t.Z

/-- Explicit size conditions sufficient to certify an individual trial. -/
structure Wide (t : Trial) : Prop where
  score : 5*(t.d : Int)+6 ≤ t.J
  last : 4 ≤ t.L
  valid : 4 ≤ t.clipL
  margin : (t.n : Int) ≤ t.J+(t.d : Int)*t.cutoff
  long : ∀ i, 1 ≤ i → i ≤ t.d → t.clipL+2*(t.d : Int)+6 ≤ t.K i
  gap : ∀ i, 1 ≤ i → i ≤ t.d → 5*(t.d : Int)+6 ≤ t.J-t.K i
  space : ∀ i, 1 ≤ i → i ≤ t.d → 3*(t.d : Int)*((t.d : Int)+1)+3 ≤
    t.Y i+t.J-t.K i-(t.d : Int)-2*(i : Int)
  exclude : ∀ i, 1 ≤ i → i ≤ t.d → t.Y i+t.B+G i < (i : Int)*(t.J+1)+2
  previous : ∀ i, 2 ≤ i → i ≤ t.d → t.K i ≤ t.B

private theorem first (j : Int) (r : Nat) (y : Int) : descend j r y r = y := by
  cases r with
  | zero => rfl
  | succ r => rw [descend,if_pos (Nat.le_refl _)]

private theorem down (hi : 1 ≤ i) (le : i ≤ r) :
    descend j r y (i-1) = descend j r y i-2-askSize j i (descend j r y i) := by
  induction r generalizing y with
  | zero => omega
  | succ r ih =>
    by_cases eq : i = r+1
    · subst i
      rw [Nat.add_sub_cancel,first,descend,if_neg (by omega),first]
    rw [descend,if_neg (by omega),descend,if_neg (by omega)]
    exact ih (by omega)

theorem top (t : Trial) : t.Y t.d = 2*(t.h : Int) := first _ _ _

theorem step (hi : 1 ≤ i) (le : i ≤ t.d) : t.Y (i-1) = t.Y i-2-t.K i := down hi le

theorem bounds (t : Trial) (hi : 1 ≤ i) : 0 ≤ t.rem i ∧ t.rem i < (i : Int) :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem identity (t : Trial) (i : Nat) :
    t.Y i+t.err i = (i : Int)*(t.J+3-t.K i) := by
  rw [err,rem,K,askSize,Int.sub_sub_self,Int.mul_comm]
  have := Int.ediv_mul_add_emod (t.Y i+G i-2) (i : Int)
  omega

theorem floor (t : Trial) (hi : 1 ≤ i) :
    (i : Int)*(t.J-t.K i+3) ≤ t.Y i+G i-2 ∧
      t.Y i+G i-2 < (i : Int)*(t.J-t.K i+4) := by
  have eq := t.identity i
  have r := t.bounds hi
  rw [err] at eq
  rw [show t.J-t.K i+3=t.J+3-t.K i by omega,
    show t.J-t.K i+4=t.J+3-t.K i+1 by omega,Int.mul_add _ _ 1,Int.mul_one]
  omega

theorem telescope (hi : 1 ≤ i) (le : i ≤ t.d) :
    (i : Int)*t.Y (i-1)+(i : Int)*(t.J+5) = ((i : Int)+1)*t.Y i+t.err i := by
  rw [step hi le]
  have := t.identity i
  grind

theorem top_credit (t : Trial) : t.credit t.d=0 := by
  rw [credit,top]
  grind

theorem final_credit (t : Trial) :
    t.credit 0+1=(t.n : Int)-t.J-(t.d : Int)*t.clipL+t.L-1 := by
  rw [credit,J,L]
  grind

theorem pass_iff (t : Trial) : t.Pass ↔ t.J+(t.d : Int)*t.L+1 ≤ t.n := by
  unfold Pass Z J
  omega

theorem Wide.equal (wide : t.Wide) (pass : t.Pass) : t.clipL=t.L := by
  have high := t.pass_iff.mp pass
  have margin := wide.margin
  rw [clipL]
  apply Int.min_eq_left
  apply Int.le_of_not_gt
  intro small
  have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt small) (by omega : 0 ≤ (t.d : Int))
  omega

theorem Wide.accept (wide : t.Wide) (cap : t.L ≤ t.credit 0+1) : t.Pass := by
  have high := t.final_credit
  have margin := wide.margin
  rw [pass_iff]
  by_cases e : t.L ≤ t.cutoff
  · rw [clipL,Int.min_eq_left e] at high
    omega
  rw [clipL,Int.min_eq_right (by omega)] at high
  omega

theorem pay (hi : 1 ≤ i) (le : i ≤ t.d) :
    t.credit (i-1)=t.credit i+t.K i-t.clipL-1 := by
  rw [credit,credit,step hi le,show ((i-1 : Nat) : Int)=(i : Int)-1 by omega]
  grind

end Trial

end HHW.Budget.Extra
