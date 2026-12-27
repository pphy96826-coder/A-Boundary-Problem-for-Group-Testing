import Budget.ExtraExact

/-!
# Eventual affine translation

An admissible shift is chosen so that every stage has the same
division remainder before and after translation. The lcm through d+1
always works. Smaller multipliers can be used when they meet the
displayed divisibility conditions.
-/

namespace HHW.Budget.Extra

open Trial

variable {d n h i r : Nat} {t u : Trial}

def P (d : Nat) := d*(d+1)*(d+2)+2
def Q (d : Nat) := d*d*(d+1)/2

def Admissible (d r : Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ d → i*(i+1) ∣ r*d*(d+1)

def common : Nat → Nat
  | 0 => 1
  | k+1 => Nat.lcm (k+1) (common k)

theorem common_pos (d : Nat) : 0 < common d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih => exact Nat.lcm_pos (Nat.succ_pos _) ih

theorem common_dvd (hi : 1 ≤ i) (le : i ≤ d) : i ∣ common d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases top : i=d+1
    · subst i
      exact Nat.dvd_lcm_left _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_right _ _)

theorem common_ok (d : Nat) : Admissible d (common (d+1)) := by
  intro i hi le
  have cp : Nat.Coprime i (i+1) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_self_add_right,Nat.gcd_one_right]
  have left := common_dvd hi (by omega : i ≤ d+1)
  have right := common_dvd (by omega : 1 ≤ i+1) (by omega : i+1 ≤ d+1)
  rw [Nat.mul_assoc]
  exact Nat.dvd_trans (cp.mul_dvd_of_dvd_of_dvd left right) (Nat.dvd_mul_right ..)

private theorem twice (d : Nat) : 2*Q d=d*d*(d+1) := by
  have div : 2 ∣ d*d*(d+1) := by
    rcases (by omega : d=2*(d/2) ∨ d=2*(d/2)+1) with e | e
    · exact ⟨(d/2)*d*(d+1),by grind⟩
    exact ⟨d*d*(d/2+1),by grind⟩
  exact Nat.mul_div_cancel' div

private theorem shift_core {a b : Int} (cnt : t.d=u.d)
    (ht : 2*(u.h : Int)-2*(t.h : Int)=(t.d : Int)*a)
    (root : u.J-t.J=2*b)
    (start : ((t.d : Int)+1)*(t.d : Int)*a=(t.d : Int)*((t.d : Int)+1)*b-a)
    (div : ∀ i : Nat, 1 ≤ i → i ≤ t.d → (i : Int)*((i : Int)+1) ∣ a) :
    u.Z=t.Z := by
  let step := fun i : Nat => ((i : Int)+1)*(u.Y i-t.Y i)=(i : Int)*((i : Int)+1)*b-a
  have all : ∀ i, i ≤ t.d → step i := by
    apply descend_all
    · unfold step
      rw [top,cnt,top,←cnt,ht]
      grind
    intro i hi id eq
    unfold step at eq ⊢
    obtain ⟨c,dc⟩ := div i hi id
    clear div start ht
    have move : u.Y i-t.Y i=(i : Int)*(b-c) := by
      apply Int.eq_of_mul_eq_mul_left (by omega : (i : Int)+1 ≠ 0)
      rw [eq,dc]
      grind
    have rem_eq : u.rem i=t.rem i := by
      rw [rem,rem,show u.Y i+G i-2=t.Y i+G i-2+(i : Int)*(b-c) by omega]
      exact Int.add_mul_emod_self_left ..
    have err_eq : u.err i=t.err i := by rw [err,err,rem_eq]
    have low := telescope hi id
    have high := telescope hi (by omega : i ≤ u.d)
    rw [show ((i-1 : Nat) : Int)=(i : Int)-1 by omega]
    grind
  clear div root start
  have last := all 0 (Nat.zero_le _)
  simp only [step,Int.natCast_zero,Int.zero_add,Int.one_mul,Int.zero_mul] at last
  unfold Z L
  rw [←cnt]
  grind

theorem shift_Z (ok : Admissible d r) (n h : Nat) :
    (Trial.mk d (n+r*P d) (h+r*Q d)).Z=(Trial.mk d n h).Z := by
  let a := (r : Int)*d*((d : Int)+1)
  let b := (r : Int)*((d : Int)*((d : Int)+1)+1)
  have hq := congrArg (fun x : Nat => (x : Int)) (twice d)
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2 : Nat) : Int)=2 from rfl] at hq
  apply shift_core (t := ⟨d,n,h⟩) (u := ⟨d,n+r*P d,h+r*Q d⟩) (a := a) (b := b) rfl
  · simp only [Int.natCast_add,Int.natCast_mul,a]
    grind
  · simp only [J,P,Int.natCast_add,Int.natCast_mul,Int.natCast_one,b,
      show ((2 : Nat) : Int)=2 from rfl]
    grind
  · unfold a b
    grind
  · intro i hi id
    have e := Int.ofNat_dvd.mpr (ok i hi id)
    simpa only [Int.natCast_mul,Int.natCast_add,Int.natCast_one] using e

theorem translated_iff (hd : 1 ≤ d) (size : 128*(d+1)^4 ≤ n) (ok : Admissible d r) :
    Solvable (d+1) (n+r*P d) d (h+r*Q d) ↔ Solvable (d+1) n d h := by
  rw [extra_iff hd (by omega : 128*(d+1)^4 ≤ n+r*P d),extra_iff hd size,Pass,Pass,
    shift_Z ok]

def Best (d n h : Nat) : Prop := Solvable (d+1) n d h ∧ ∀ k, Solvable (d+1) n d k → h ≤ k

theorem best_exists (hd : 1 ≤ d) (size : 128*(d+1)^4 ≤ n) : ∃ h, Best d n h := by
  obtain ⟨k,_,_,_,yes,no⟩ := crossing hd size
  exact ⟨k,yes,fun h s => Nat.le_of_not_gt (fun lt => no (s.lift (by omega)))⟩

theorem translation (hd : 1 ≤ d) (size : 128*(d+1)^4 ≤ n) (ok : Admissible d r)
    (first : Best d n h) : Best d (n+r*P d) (h+r*Q d) := by
  refine ⟨(translated_iff hd size ok).mpr first.1,?_⟩
  intro k s
  have pos : 1 ≤ h := by
    obtain ⟨l,hl,_,_,_,no⟩ := crossing hd size
    exact Nat.le_of_not_gt fun lt => no (first.1.lift (by omega))
  have previous := (translated_iff (h := k-r*Q d) hd size ok).mp (s.lift (by omega))
  have := first.2 _ previous
  omega

#print axioms common_ok
#print axioms shift_Z
#print axioms translated_iff
#print axioms translation

end HHW.Budget.Extra
