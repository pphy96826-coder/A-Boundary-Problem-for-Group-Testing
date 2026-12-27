import Budget.ExtraLower
import Budget.ExtraFinish

/-!
# Achieving a passing trial height

A negative answer to a prescribed pool leaves the critical-budget
problem. A positive answer increases the number of marks by one.
The terminal query then uses the prefix strategy.
-/

namespace HHW.Budget.Extra

open Equal
open Lower (avoid)

variable {i h d : Nat} {U V p : List Nat} {R : List (List Nat)} {t : Trial}

private theorem critical_build (w : Family U R) (lo : LowerSize R)
    (count : i+R.length=d)
    (space : R.flatten.length+3*d*(d+1)+3 ≤ U.length)
    (charge : (i : Int)*(index h i U R+1) ≤ surplus h R+Trial.G i) :
    Solve i h U (i+R.length) R := by
  have gate : 1 ≤ i → R.flatten.length+2*(i+R.length)*(i+1)+R.length*i+3 ≤
      U.length+total gamma i := by
    intro _
    rw [count]
    have le := Nat.mul_le_mul_left (2*d) (by omega : i+1 ≤ d+1)
    have le' := Nat.mul_le_mul (by omega : R.length ≤ d) (by omega : i ≤ d+1)
    have eq : 3*d*(d+1)=2*d*(d+1)+d*(d+1) := by grind
    omega
  apply (marked_iff w lo gate).mpr
  rw [target_le]
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((3 : Nat) : Int)=3 from rfl]
  unfold index surplus Trial.G at charge
  grind

structure Stage (t : Trial) (i h : Nat) (U : List Nat) (R : List (List Nat)) : Prop where
  count : i+R.length = t.d
  elapsed : h+R.length=t.h
  score : index h i U R=t.J
  amount : surplus h R=t.Y i
  long : ∀ p ∈ R, t.clipL+2*(t.d : Int)+6 ≤ (p.length : Int)

theorem Stage.initial (t : Trial) : Stage t t.d t.h (List.range t.n) [] := by
  exact ⟨by simp,by simp,by simp [index,Trial.J],by simp [surplus,t.top],by simp⟩

theorem Stage.height (a : Stage t i h U R) (wide : t.Wide) (pass : t.Pass) : i+1 ≤ h := by
  have low := wide.last
  have cnt := a.count
  have time := a.elapsed
  have pos := Int.mul_nonneg (by omega : 0 ≤ (t.d : Int)) (by omega : 0 ≤ t.L)
  unfold Trial.Pass Trial.Z at pass
  omega

theorem Stage.space (a : Stage t i h U R) (wide : t.Wide) (hi : 1 ≤ i) :
    R.flatten.length+3*t.d*(t.d+1)+3+(t.K i).toNat ≤ U.length := by
  obtain ⟨count,_,score,amount,_⟩ := a
  have space := wide.space i hi (by omega)
  have long := wide.long i hi (by omega)
  have last := wide.valid
  unfold index at score
  unfold surplus at amount
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((3 : Nat) : Int)=3 from rfl]
  omega

theorem Stage.advance (a : Stage t i h U R) (wide : t.Wide) (hi : 1 ≤ i)
    (ht : i+1 ≤ h) (len : (p.length : Int)=t.K i) :
    Stage t (i-1) (h-1) U (p::R) := by
  obtain ⟨count,time,score,amount,long⟩ := a
  have eq := Trial.step hi (by omega : i ≤ t.d)
  refine ⟨by rw [List.length_cons]; omega,by rw [List.length_cons]; omega,?_,?_,?_⟩
  · unfold index at score ⊢
    rw [List.length_cons]
    omega
  · unfold surplus at amount ⊢
    rw [List.flatten_cons,List.length_append]
    omega
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | old
    · have := wide.long i hi (by omega)
      omega
    exact long _ old

theorem Stage.negative (a : Stage t i h U R) (wide : t.Wide) (hi : 1 ≤ i)
    (ht : i+1 ≤ h) (w : Family V R) (len : (V.length : Int)+t.K i=U.length) :
    Solve i (h-1) V (i+R.length) R := by
  have room := a.space wide hi
  obtain ⟨count,time,score,amount,long⟩ := a
  have last := wide.valid
  apply critical_build w (d := t.d) _ count (by omega)
  · have eq : index (h-1) i V R+1=t.J-t.K i+3 := by
      unfold index at score ⊢
      omega
    rw [eq]
    have charge := (t.floor hi).1
    unfold surplus at amount ⊢
    omega
  · intro p hp
    have := long p hp
    omega

theorem Stage.stop (a : Stage t 0 h U R) (wide : t.Wide) (pass : t.Pass) (w : Family U R) :
    Solve 1 h U (0+R.length) R := by
  obtain ⟨count,time,_,amount,long⟩ := a
  have cnt : R.length=t.d := by omega
  have last := wide.last
  rw [wide.equal pass] at long
  have eq : (R.flatten.length : Int)+2=2*(h : Int)+t.L := by
    unfold surplus at amount
    unfold Trial.L
    omega
  apply final_upper w (l := t.L.toNat) (by omega) _ _ (by omega)
  · intro p hp
    have := long p hp
    omega
  · unfold Trial.Pass Trial.Z at pass
    rw [cnt]
    apply Int.ofNat_le.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,
      Int.toNat_of_nonneg (by omega : 0 ≤ t.L)]
    rw [Int.add_mul,Int.one_mul]
    omega

theorem realize (a : Stage t i h U R) (wide : t.Wide) (pass : t.Pass) (w : Family U R) :
    Solve (i+1) h U (i+R.length) R := by
  induction i using Nat.strongRecOn generalizing h U R with
  | ind i ih =>
    by_cases empty : i=0
    · subst i
      exact a.stop wide pass w
    have hi : 1 ≤ i := by omega
    have ht := a.height wide pass
    have room := a.space wide hi
    have cnt := a.count
    have last := wide.valid
    have big := wide.long i hi (by omega)
    obtain ⟨p,np,sub,len,free⟩ := w.free_set (k := (t.K i).toNat) (by omega)
    have size : (p.length : Int)=t.K i := by omega
    have bound := avoid_len w.unique np sub
    have neg := a.negative wide hi ht (w.negative free) (by omega)
    have pos := ih (i-1) (by omega) (a.advance wide hi ht size) (w.insert np (by omega) sub free)
    rw [show i-1+1=i by omega,show i-1+(p::R).length=i+R.length by rw [List.length_cons]; omega] at pos
    rw [show h=h-1+1 by omega]
    exact Tree.ask p (Nat.le_succ _) (.inr (Nat.lt_succ_self _))
      (Tree.mono neg (fun _ hx => noValid hx.1 hx.2))
      (Tree.mono pos (fun _ hx => addValid hx.1 hx.2))

theorem trial_upper (wide : t.Wide) (pass : t.Pass) : Solvable (t.d+1) t.n t.d t.h := by
  have w : Family (List.range t.n) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  exact realize (Stage.initial t) wide pass w

theorem trial_iff (wide : t.Wide) : Solvable (t.d+1) t.n t.d t.h ↔ t.Pass :=
  ⟨trial_lower wide,trial_upper wide⟩

#print axioms trial_upper
#print axioms trial_iff

end HHW.Budget.Extra
