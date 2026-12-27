import Budget.EqualProjection
import Budget.EqualTools
import Synchronization

/-!
# A fifth-power layer estimate and a smaller sufficient region

Short trees with n ≤ 4d+2 satisfy 2n+8d ≤ 5h+9. This implies
individual optimality throughout 3n ≤ 8d and gives a smaller
sufficient population for the critical-budget lower bound.

The fifth power lets us use integer arithmetic at the slope 16/5.
The finite check at d ≤ 39 uses ordinary counts, synchronized
parity counts, and the first split after a marked triple.
-/

namespace HHW.Budget.Equal

open Lower (binom binom_succ)

variable {a b d h j n i r t : Nat} {U : List Nat} {R : List (List Nat)}

private theorem vertical (n d : Nat) :
    (n+1-d)*binom (n+1) d = (n+1)*binom n d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.sub_mul,Profile.binom_product,binom_succ,Nat.mul_add]
    omega

private theorem lift_row (le : a*(n+1-d) ≤ b*(n+1)) :
    a*binom n d ≤ b*binom (n+1) d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [Nat.mul_left_comm (n+1) a, ←vertical, Nat.mul_left_comm (n+1) b,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ le

private theorem step (hi : 16 ≤ i) :
    (4*65*66*67)*binom (4*i) i ≤ (49*50*51)*binom (4*(i+1)) (i+1) := by
  have p := lift_row (n := 4*i) (d := i) (a := 65) (b := 49) (by omega)
  have q := lift_row (n := 4*i+1) (d := i) (a := 66) (b := 50) (by omega)
  have r := lift_row (n := 4*i+2) (d := i) (a := 67) (b := 51) (by omega)
  have z : 4*binom (4*i+3) i = binom (4*(i+1)) (i+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i)
    rw [show 4*(i+1) = 4*i+3+1 by omega, Profile.binom_product, ← Nat.mul_assoc]
    rw [show 4*i+3+1 = (i+1)*4 by omega]
  rw [show 4*i+1+1 = 4*i+2 by omega] at q
  rw [show 4*i+2+1 = 4*i+3 by omega] at r
  omega

private theorem fifth_step (le : a*d ≤ b*n) (cmp : 2^r*b^5 ≤ a^5) (pos : 1 ≤ b)
    (low : 2^h < 2^10*d^5) : 2^(h+r) < 2^10*n^5 := by
  have pow := Nat.pow_le_pow_left le 5
  rw [Nat.mul_pow,Nat.mul_pow] at pow
  have prod := Nat.le_trans (Nat.mul_le_mul_right (d^5) cmp) pow
  have big := Nat.mul_lt_mul_of_pos_left low (Nat.pow_pos (a:=2) (n:=r) (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a := b^5)
  have bigger := Nat.mul_lt_mul_of_pos_left big (Nat.pow_pos (n:=5) pos)
  rw [Nat.pow_add]
  calc
    b^5 * (2^h * 2^r) = b^5 * (2^r * 2^h) := by rw [Nat.mul_comm (2^h)]
    _ < b^5 * (2^r * (2^10 * d^5)) := bigger
    _ = 2^10 * (2^r*b^5*d^5) := by grind
    _ ≤ 2^10 * (b^5*n^5) := Nat.mul_le_mul_left _ prod
    _ = b^5 * (2^10*n^5) := by rw [Nat.mul_left_comm]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem large_base : 2^(16*40) < 2^10*(binom (4*40) 40)^5 := by decide +kernel

set_option maxRecDepth 6000 in
private theorem fifth_base (hi : 40 ≤ i) :
    2^(16*i) < 2^10*(binom (4*i) i)^5 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i = 40
    · subst i
      exact large_base
    cases i with
    | zero => omega
    | succ i =>
      have smaller := ih i (by omega) (by omega)
      rw [Nat.mul_succ]
      exact fifth_step (step (by omega : 16 ≤ i)) (by decide) (by decide) smaller

theorem fifth_count (hi : 40 ≤ i) (ht : t ≤ 2) :
    2^(16*i+2*t) < 2^10*(binom (4*i+t) i)^5 := by
  induction t with
  | zero => exact fifth_base hi
  | succ t ih =>
    have prev := ih (by omega)
    rw [Nat.mul_succ 2,← Nat.add_assoc, ← Nat.add_assoc (4*i)]
    exact fifth_step (lift_row (n:=4*i+t) (d:=i) (a:=33) (b:=25) (by omega))
      (by decide) (by decide) prev

open Lower (avoid Valid Touch)
open Marked (effective sizes)
open Synchronization (levels)

/-- Simultaneous capacity count over the levels congruent to d modulo two. -/
def mass (n d : Nat) : Nat := ((levels d).map (binom n)).sum

/-- Test total capacity, capacity after a marked triple, then both
    child capacities of the next test. The indices v and r count all
    surviving labels and the remaining members of the triple on a miss. -/
def screen (n d : Nat) : Bool :=
  let h := (2*n+8*d-10)/5
  let a := mass n d - mass (n-3) d
  (2^h < binom n d) || (2^h < mass n d) || (2^(h-1) < a) ||
    ((List.range (n+1)).all fun v =>
      (List.range 4).all fun r =>
        let b := mass v d - mass (v-r) d
        (2^(h-2) < b) || (2^(h-2) < a-b))

variable {p q V : List Nat}

private theorem additivity (U D : List Nat) (R : List (List Nat)) (q : List Nat) :
    Synchronization.total U D R = Synchronization.total (avoid U q) D R +
      Synchronization.total U D (q::R) := by
  induction D with
  | nil => rfl
  | cons k D ih =>
    unfold Synchronization.total at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [Lower.count_split U k R q,ih]
    omega

private theorem single_mass (U : List Nat) (d : Nat) (p : List Nat) :
    Synchronization.total U (levels d) [p] =
      mass U.length d - mass (avoid U p).length d := by
  have eq := additivity U (levels d) [] p
  have base (V : List Nat) : Synchronization.total V (levels d) [] = mass V.length d := by
    have each (k : Nat) : Lower.count V k [] = binom V.length k := rfl
    simp [Synchronization.total,mass,each]
  rw [base,base] at eq
  omega

/-- A marked triple gives a finite collection of possible capacity
    inequalities for the next query, with no assumption on its size. -/
private theorem triple_split (nd : U.Nodup) (lt : d < U.length)
    (s : Solve b (h+1) U d [p]) :
    ∃ v r, v ≤ U.length ∧ r ≤ p.length ∧
      mass v d - mass (v-r) d ≤ 2^h ∧
      mass U.length d - mass (avoid U p).length d - (mass v d - mass (v-r) d) ≤ 2^h := by
  obtain ⟨c,q,_,_,no,yes⟩ := ask s
  by_cases valid : ∃ X, Valid U d [p] X ∧ ¬ Touch q X
  · have bounds := Synchronization.parity_first_counts nd lt valid
      ⟨Tree.forget no,Tree.forget yes⟩
    have sum := additivity U (levels d) [p] q
    rw [single_mass,single_mass] at sum
    rw [single_mass] at bounds
    have nv : (avoid U q).Nodup := nd.sublist (List.filter_sublist ..)
    have le := effective_le nv p
    have size := sizes U q
    have len := sizes (avoid U q) p
    have eq : (avoid U q).length - (effective (avoid U q) p).length =
        (avoid (avoid U q) p).length := by omega
    refine ⟨(avoid U q).length,_,by omega,le,?_⟩
    rw [eq]
    omega
  have t : Solve c h U d [p] := by
    apply yes.mono
    intro X hx
    exact ⟨hx,Classical.byContradiction fun bad => valid ⟨X,hx,bad⟩⟩
  have cap := Synchronization.parity_count_le nd lt (Tree.forget t)
  rw [single_mass] at cap
  exact ⟨0,0,by omega,by omega,by simp,by simpa using cap⟩

private theorem block_triple (size : d < n) (big : 2 ≤ h)
    (le : 5*h+10 ≤ 2*n+8*d) (ok : screen n d)
    (s : Solvable b n d h) (np : p.Nodup) (sub : p ⊆ List.range n) (len : p.length = 3)
    (t : Solve j (h-1) (List.range n) d [p]) : False := by
  let k := (2*n+8*d-10)/5
  have hle : h ≤ k := by unfold k; omega
  have av : (avoid (List.range n) p).length = n-3 := by
    have a := avoid_len List.nodup_range np sub
    rw [List.length_range] at a
    omega
  have dn : d < (List.range n).length := by simpa using size
  have cap1 := Lower.count_le List.nodup_range (Lower.ofSolvable s.forget)
  change binom (List.range n).length d ≤ 2^h at cap1
  rw [List.length_range] at cap1
  have cap2 := Synchronization.binomial_sum_le size s.forget
  change mass n d ≤ 2^h at cap2
  have cap3 := Synchronization.parity_count_le List.nodup_range dn (Tree.forget t)
  rw [single_mass,List.length_range,av] at cap3
  have ce1 := Nat.pow_le_pow_right (by decide : 0 < 2) hle
  have ce2 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h-1 ≤ k-1)
  have ce3 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h-2 ≤ k-2)
  unfold screen at ok
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  rcases ok with ((e|e)|e)|e
  · unfold k at ce1; omega
  · unfold k at ce1; omega
  · unfold k at ce2; omega
  rw [show h-1 = h-2+1 by omega] at t
  obtain ⟨v,r,hv,hr,bnds⟩ := triple_split List.nodup_range dn t
  rw [List.length_range] at hv
  rw [List.length_range,av] at bnds
  have z := e v (by omega) r (by omega)
  unfold k at ce3
  omega

/-- For populations near 4d, the few small layers that need more
    than the ordinary input count are covered by the first two tests. -/
private theorem linear_of_screen
    (finite : ∀ i : Fin 39, ∀ t : Fin 3, screen (4*(i.val+1)+t.val) (i.val+1) = true)
    (dn : d < n) (short : h+2 ≤ n) (small : n ≤ 4*d+2)
    (s : Solvable b n d h) : 2*n+8*d ≤ 5*h+9 := by
  induction h using Nat.strongRecOn generalizing n d b with
  | ind h ih =>
    apply Nat.le_of_not_gt
    intro bad
    have hd : 1 ≤ d := by omega
    have high := twice_bad dn short s
    by_cases less : n < 4*d
    · cases d with
      | zero => omega
      | succ d =>
        cases n with
        | zero => omega
        | succ n =>
          obtain ⟨k,rfl,u⟩ := shortStep dn (by omega) s
          have := ih k (by omega) (by omega) (by omega) (by omega) u
          omega
    by_cases big : 40 ≤ d
    · have cap := Lower.count_le List.nodup_range (Lower.ofSolvable s.forget)
      change binom (List.range n).length d ≤ 2^h at cap
      rw [List.length_range] at cap
      let t := n-4*d
      have cnt := fifth_count big (show t ≤ 2 by unfold t; omega)
      rw [show 4*d+t = n by unfold t; omega] at cnt
      have exp := Nat.lt_of_lt_of_le cnt
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 5))
      rw [←Nat.pow_mul,←Nat.pow_add] at exp
      exact Nat.not_le_of_gt exp (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
    have cert := finite ⟨d-1,by omega⟩ ⟨n-4*d,by omega⟩
    change screen (4*(d-1+1)+(n-4*d)) (d-1+1) = true at cert
    rw [show d-1+1 = d by omega,show 4*d+(n-4*d) = n by omega] at cert
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨c,q,_,_,no,yes⟩ := ask s
      let U := List.range n
      have nd : U.Nodup := List.nodup_range
      have sz := sizes U q
      have lu : U.length = n := List.length_range
      by_cases big : 3 ≤ (effective U q).length
      · let p := (effective U q).take 3
        have sub : p.Sublist U := (List.take_sublist ..).trans (List.filter_sublist ..)
        have np := nd.sublist sub
        have lp : p.length = 3 := by unfold p; rw [List.length_take,Nat.min_eq_left big]
        have pq : p ⊆ q := (List.take_subset ..).trans effective_sub
        have t : Solve c h U d [p] := by
          apply yes.mono
          intro X hx
          obtain ⟨i,ix,ip⟩ := headValid hx
          exact ⟨tailValid hx,i,ix,pq ip⟩
        exact block_triple dn (by omega) (by omega) cert s np sub.subset lp t
      have neg : Solvable c (avoid U q).length d h :=
        (full_iff (nd.sublist (List.filter_sublist ..))).mp (miss no)
      have := ih h (by omega) (by omega) (by omega) (by omega) neg
      omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem finite_screen : ∀ i : Fin 39, ∀ t : Fin 3,
    screen (4*(i.val+1)+t.val) (i.val+1) = true := by decide +kernel

/-- The affine bound for all short trees meeting n ≤ 4d+2.
    The budget is arbitrary, including any unrestricted tree. -/
theorem fifth_linear (dn : d < n) (short : h+2 ≤ n) (small : n ≤ 4*d+2)
    (s : Solvable b n d h) : 2*n+8*d ≤ 5*h+9 :=
  linear_of_screen finite_screen dn short small s

theorem unrestricted_linear (dn : d < n) (short : h+2 ≤ n) (small : n ≤ 4*d+2)
    (s : HHW.Solvable n d h) : 2*n+8*d ≤ 5*h+9 :=
  fifth_linear dn short small (of_plain s)

/-- A finite sufficient condition for individual optimality in
    the unrestricted problem. -/
theorem three_eighths (_hd : 1 ≤ d) (dn : d < n) (dense : 3*n ≤ 8*d) :
    M n d = n-1 := by
  apply M_individual.mpr
  apply (individual_iff (by omega)).mpr
  intro s
  have := unrestricted_linear dn (by omega) (by omega) s
  omega

theorem three_eighths_threshold (hn : 2 ≤ n) : dStar n ≤ (3*n+7)/8 :=
  (individual_at_iff (by omega : 1 ≤ (3*n+7)/8) (by omega)).mp
    (three_eighths (by omega) (by omega) (by omega))

theorem finite_interval (hn : 27 ≤ n) : n/3+1 ≤ dStar n ∧ dStar n ≤ (3*n+7)/8 :=
  ⟨dStar_lower hn,three_eighths_threshold (by omega)⟩

theorem three_eighths_boundary (hd : 1 ≤ d) : 8*d/3 ≤ B d :=
  (B_iff hd (by omega : d < 8*d/3)).mp (three_eighths hd (by omega) (by omega))

theorem third_offset (hd : 1 ≤ d) : 3*gamma d ≤ d+2 := by
  obtain ⟨k,last⟩ := exists_last (d-1) d hd
  rw [gamma_eq last]
  have := last.unrestricted_le
  have := three_eighths_boundary hd
  omega

/-- The critical projection requires only 2J ≥ d+8. -/
theorem fifth_height (hd : 1 ≤ d) (dn : d < n) (short : h+2 ≤ n)
    (score : d+8+4*h ≤ 2*(n+3*d)) (s : Solvable b n d h) : 3*d ≤ h+1 := by
  by_cases big : 4*d ≤ n
  · exact four_height hd big s
  have := fifth_linear dn short (by omega) s
  omega

theorem fifth_criterion (large : r+8 ≤ 2*j) : Criterion gamma j r := by
  intro d n h hd dr dn short score s
  have ht := fifth_height hd dn short (by omega) s
  have pay := gamma_bound hd
  omega

/-- A height lower bound valid from roughly half a square onward.
    The number d may also be one. -/
theorem fifth_marked_lower (hd : 1 ≤ d) (fam : Family U R)
    (space : 2*R.flatten.length + d*d+4*d+7 ≤ 2*(U.length + R.length + total gamma d))
    (s : Solve d h U (d+R.length) R) :
    target U.length R.length d R.flatten.length (total gamma d) ≤ h := by
  have wide : 2*R.length+5*d ≤ 2*U.length := by
    have g := total_bound d
    have marks : 2*R.length ≤ R.flatten.length :=
      (show Family R.flatten R from ⟨fam.apart,fam.apart,List.Subset.refl _,fam.size⟩).card
    have := Nat.mul_le_mul_left d hd
    omega
  by_cases enough : 2*(U.length+R.length)+5*d ≤ 4*h+7
  · rw [target_le]
    have le := Nat.mul_le_mul_left (d+1) enough
    have a : 2*d*(U.length+R.length+3*d+1)+2*(U.length+R.length)+7*(d+1) =
        (d+1)*(2*(U.length+R.length)+5*d)+d*d+4*d+7 := by grind
    have b : (d+1)*(4*h+7) = 2*(2*(d+1)*h) + 7*(d+1) := by grind
    rw [Nat.mul_assoc 2 d] at a
    omega
  let j := U.length+R.length+3*d-2*h
  have cr : Criterion gamma j d :=
    fifth_criterion (r := d) (j := j) (by unfold j; omega)
  have bound := account cr fam (Nat.le_refl _) (.inr (by unfold j; omega)) s
  rw [target_le]
  have a : d*(U.length+R.length+3*d+1) = d*(j+1)+d*(2*h) := by
    rw [← Nat.mul_add]
    exact congrArg (d*·) (by unfold j; omega)
  have b : 2*(d+1)*h = d*(2*h) + 2*h := by grind
  omega

theorem fifth_lower (hd : 1 ≤ d) (space : d*d+4*d+7 ≤ 2*(n+total gamma d))
    (s : Solvable d n d h) : target n 0 d 0 (total gamma d) ≤ h := by
  have fam : Family (List.range n) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  simpa using fifth_marked_lower hd fam (by simpa using space) s

#print axioms finite_screen
#print axioms fifth_count
#print axioms fifth_linear
#print axioms unrestricted_linear
#print axioms three_eighths
#print axioms three_eighths_threshold
#print axioms finite_interval
#print axioms three_eighths_boundary
#print axioms third_offset
#print axioms fifth_marked_lower
#print axioms fifth_lower

end HHW.Budget.Equal
