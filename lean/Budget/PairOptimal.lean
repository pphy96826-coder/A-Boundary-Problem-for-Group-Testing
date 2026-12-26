import Budget.PairCoverage

/-!
# One-dimensional optimization of the grouping estimate

When the sum x of the first two entries is prescribed, split x evenly
and balance the other g-2 entries, keeping a largest one for last.
Both branches of the grouping estimate are then simultaneously optimal.

This file concerns the estimate delivered by the grouping construction.
Failure of that estimate to meet the joint lower bound does not itself
rule out a different construction.
-/

namespace HHW.ExactPairs

open Group (tri mass)
open Balance (Near first second smallA smallB smallC)

variable {g d x m q a b c : Nat} {xs : List Nat}

namespace Balance

private theorem tangent_strict (k q : Nat) :
    2*k*q ≤ 2*tri k + q*(q+1) ∧
    (2*k*q = 2*tri k + q*(q+1) → k = q ∨ k = q+1) := by
  rw [Group.tri_twice,Nat.mul_assoc 2 k q]
  have e : k*(k-1)+k = k*k := by
    cases k with
    | zero => rfl
    | succ k => rw [Nat.add_sub_cancel,← Nat.mul_succ]
  have t : k*q+k*q+k ≤ k*k + q*(q+1) ∧
      (k*q+k*q+k = k*k+q*(q+1) → k=q ∨ k=q+1) := by
    by_cases le : k ≤ q
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_comm z k]
      omega
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q+1 ≤ k)
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm z q]
      omega
  omega

private theorem total_tangent (q : Nat) (xs : List Nat) :
    2*xs.sum*q ≤ 2*mass xs + xs.length*q*(q+1) ∧
    (2*xs.sum*q = 2*mass xs + xs.length*q*(q+1) → Near q xs) := by
  induction xs with
  | nil => simp [mass,Near]
  | cons k xs ih =>
    have h := tangent_strict k q
    rw [show mass (k :: xs) = tri k + mass xs from rfl,List.length_cons,
      Nat.succ_mul xs.length q,List.sum_cons,Nat.mul_add 2,Nat.add_mul _ _ (q+1),
      Nat.mul_add 2,Nat.add_mul (2*k)]
    refine ⟨by omega,?_⟩
    intro eq i mem
    rcases List.mem_cons.mp mem with rfl | inTail
    · omega
    exact ih.2 (by omega) _ inTail

theorem minimum (hm : 1 ≤ m) (len : xs.length=m) (sum : xs.sum=d) :
    S d m ≤ mass xs ∧ (mass xs = S d m → Near (d/m) xs) := by
  have h := total_tangent (d/m) xs
  rw [len,sum] at h
  have e := S_twice hm d
  exact ⟨by omega,fun eq => h.2 (by omega)⟩

theorem tail_bounds (h : Near q xs) :
    xs.length*q ≤ xs.sum ∧ xs.sum ≤ xs.length*q + xs.length := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    have a := h k (.head _)
    have b := ih (fun i hi => h i (.tail _ hi))
    rw [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

theorem halved (x : Nat) : tri (x/2) + tri ((x+1)/2) = S x 2 := by
  have e : Near (x/2) [x/2,(x+1)/2] := by
    intro i hi
    simp at hi
    omega
  have f := mass_eq (m:=2) (d:=x) rfl (by simp; omega) e
  simpa [mass] using f

theorem product_cap (h : a+b ≤ x) : a*b ≤ x/2*((x+1)/2) := by
  have e := minimum (m:=2) (d:=a+b) (xs:=[a,b]) (by decide) rfl (by simp)
  have l : S (a+b) 2 ≤ tri a + tri b := by simpa [mass] using e.1
  have square := tri_sum ((a+b)/2) ((a+b+1)/2)
  rw [show (a+b)/2+(a+b+1)/2=a+b by omega,halved (a+b)] at square
  have f := tri_sum a b
  have cmp := Nat.mul_le_mul (by omega : (a+b)/2 ≤ x/2)
    (by omega : (a+b+1)/2 ≤ (x+1)/2)
  omega

/-- The largest entry is decreased by one in the second partition.
    This keeps all entries balanced after the deletion. -/
theorem remove_last (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ∃ c xs, xs.length+1=m ∧ xs.sum+(c+1)=d ∧
      mass xs + tri (c+1) = S d m ∧ mass xs + tri c = S (d-1) m := by
  let q := (d-1)/m
  obtain ⟨lo,hi⟩ := bounds hm (d-1)
  change m*q ≤ d-1 at lo
  change d-1 < m*q+m at hi
  have mult : (m-1)*q + q = m*q := by rw [←Nat.succ_mul,show (m-1).succ=m by omega]
  obtain ⟨xs,len,sum,near⟩ := pieces (m-1) q (d-1-q) (by omega) (by omega)
  have old : Near q (q::xs) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact .inl rfl
    exact near _ mem
  have m1 := mass_eq (d:=d-1) (m:=m)
    (by rw [List.length_cons]; omega) (by rw [List.sum_cons]; omega) old
  have m2 : Near q ((q+1)::xs) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | mem
    · exact .inr rfl
    exact near _ mem
  have len2 : ((q+1)::xs).length=m := by rw [List.length_cons]; omega
  have sum2 : ((q+1)::xs).sum=d := by rw [List.sum_cons]; omega
  have m3 : mass ((q+1)::xs) = S d m := by
    have v := identity m2
    rw [len2,sum2] at v
    have lo2 := (minimum hm len2 sum2).1
    have hi2 := S_support hm d q
    omega
  change tri q + mass xs = _ at m1
  change tri (q+1) + mass xs = _ at m3
  exact ⟨q,xs,by omega,by omega,by omega,by omega⟩

end Balance

/-- Cost above 2d, where the final entry is c+1. -/
def groupCost (g a b c : Nat) (xs : List Nat) :=
  max (tri (a+b) + mass xs + tri (c+1))
    (tri a + tri b + mass xs + tri c + (g/2-1))

/-- Cost above 2d with x as the sum of the first two entries. -/
def lineCost (g d x : Nat) :=
  max (tri x + S (d-x) (g-2))
    (S x 2 + S (d-x-1) (g-2) + (g/2-1))

theorem line_minimum (size : xs.length+3=g) (total : a+b+xs.sum+(c+1)=d) :
    lineCost g d (a+b) ≤ groupCost g a b c xs := by
  have m1 := (Balance.minimum (m:=2) (d:=a+b) (xs:=[a,b]) (by decide) rfl (by simp)).1
  have t : S (a+b) 2 ≤ tri a + tri b := by simpa [mass] using m1
  have m2 := (Balance.minimum (m:=g-2) (d:=d-(a+b)) (xs:=(c+1)::xs)
    (by omega) (by rw [List.length_cons]; omega) (by rw [List.sum_cons]; omega)).1
  have m3 := (Balance.minimum (m:=g-2) (d:=d-(a+b)-1) (xs:=c::xs)
    (by omega) (by rw [List.length_cons]; omega) (by rw [List.sum_cons]; omega)).1
  change _ ≤ tri (c+1) + mass xs at m2
  change _ ≤ tri c + mass xs at m3
  unfold groupCost lineCost
  omega

theorem line_attained (hg : 3 ≤ g) (hx : x < d) :
    ∃ a b c xs, xs.length+3=g ∧ a+b=x ∧ a+b+xs.sum+(c+1)=d ∧
      lineCost g d x = groupCost g a b c xs := by
  obtain ⟨c,xs,len,sum,e1,e2⟩ := Balance.remove_last (by omega : 1 ≤ g-2)
    (by omega : 1 ≤ d-x)
  refine ⟨x/2,(x+1)/2,c,xs,by omega,by omega,by omega,?_⟩
  unfold groupCost lineCost
  rw [show x/2+(x+1)/2=x by omega,Balance.halved x]
  omega

theorem group_cost_upper (size : xs.length+3=g) (total : a+b+xs.sum+(c+1)=d) :
    Solvable (g+d) d (2*d + groupCost g a b c xs) := by
  have up := Group.grouped_sizes total (by omega : g+d=d+xs.length+3)
  rw [Nat.add_sub_cancel] at up
  unfold groupCost
  have v := Balance.tri_sum a b
  exact up.lift (by omega)

theorem line_upper (hg : 3 ≤ g) (hx : x < d) :
    Solvable (g+d) d (2*d + lineCost g d x) := by
  obtain ⟨a,b,c,xs,size,_,total,e⟩ := line_attained hg hx
  rw [e]
  exact group_cost_upper size total

namespace Balance

/-- In an optimal partition the sum of any two entries cannot exceed
    that of the two largest entries of the balanced partition. -/
private theorem two_caps (hm : 2 ≤ m) (len : xs.length+2=m) (sum : x+xs.sum+(c+1)=d)
    (e : tri x + mass xs + tri (c+1) = S d m) :
    x ≤ first d m ∧ c+1 ≤ first d m ∧ x+(c+1) ≤ first d m + second d m := by
  have near := (minimum (by omega : 1 ≤ m) (xs:=x::(c+1)::xs) (d:=d)
    (by simp only [List.length_cons]; omega) (by simp only [List.sum_cons]; omega)).2
    (by change tri x + (tri (c+1) + mass xs) = _; omega)
  have hx := near x (.head _)
  have hc := near _ (.tail _ (.head _))
  have nn : Near (d/m) xs := fun k hk => near _ (.tail _ (.tail _ hk))
  have lo := (tail_bounds nn).1
  have diff : xs.length*(d/m)+2*(d/m) = m*(d/m) := by rw [←Nat.add_mul,len]
  have eq := Nat.div_add_mod d m
  unfold first second
  split <;> split <;> omega

private theorem gain_cap {u v : Nat}
    (bound : a+b ≤ u) (endCap : c+1 ≤ u) (total : a+b+(c+1) ≤ u+v) :
    a*b+c ≤ (u/2)*((u+1)/2)+(v-1) := by
  by_cases ha : 1 ≤ a
  · let w := u-(a+b)
    have e := product_cap (by unfold w; omega : a+(b+w) ≤ u)
    rw [Nat.mul_add] at e
    have r := Nat.le_mul_of_pos_left w ha
    unfold w at e r
    omega
  have eq : a=0 := by omega
  rw [eq,Nat.zero_mul]
  have e := product_cap (by omega : 1+(u-1) ≤ u)
  rw [Nat.one_mul] at e
  omega

theorem graph_cap (size : xs.length+3=g) (total : a+b+xs.sum+(c+1)=d)
    (eq : tri (a+b) + mass xs + tri (c+1) = S d (g-1)) :
    a*b+c ≤ graphCredit g d := by
  obtain ⟨x,z,p⟩ := two_caps (by omega : 2 ≤ g-1) (by omega) total eq
  exact gain_cap x z p

/-- Minimal cost of three selected entries. For quotient zero a uniform
    bound of one suffices, since g = 3 has the graph certificate. -/
theorem shadow_floor (size : xs.length+3=g) (total : a+b+xs.sum+(c+1)=d)
    (eq : tri a + tri b + mass xs + tri c = S (d-1) g) :
    shadowCost g d ≤ max 1 (a*b+c) := by
  let q := (d-1)/g
  have near : Near q (a::b::c::xs) :=
    (minimum (by omega : 1 ≤ g) (xs:=a::b::c::xs) (d:=d-1)
      (by simp only [List.length_cons]; omega) (by simp only [List.sum_cons]; omega)).2
      (by change tri a + (tri b + (tri c + mass xs)) = _; omega)
  have ha := near _ (.head _)
  have hb := near _ (.tail _ (.head _))
  have hc := near _ (.tail _ (.tail _ (.head _)))
  have nn : Near q xs := fun k hk => near _ (.tail _ (.tail _ (.tail _ hk)))
  have hi := (tail_bounds nn).2
  have diff : xs.length*q + 3*q = g*q := by rw [←Nat.add_mul,size]
  have div : g*q + (d-1)%g = d-1 := Nat.div_add_mod _ _
  change q*(q+if (d-1)%g+1<g then 0 else 1)+(q+if (d-1)%g+2<g then 0 else 1)
    ≤ max 1 (a*b+c)
  by_cases zero : q=0
  · rw [zero,Nat.zero_mul]
    split <;> omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> split <;> split <;>
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.add_zero] <;>
    omega

end Balance

/-- The graph test and shadow test exhaust the cases where the grouping
    estimate meets the envelope. -/
theorem group_necessary (size : xs.length+3=g) (total : a+b+xs.sum+(c+1)=d)
    (hit : 2*d + groupCost g a b c xs ≤ envelope g d) :
    g/2-1 ≤ graphCredit g d ∨ shadowCost g d ≤ g/2-1 := by
  have e := Balance.tri_sum a b
  have z : tri (c+1) = tri c + c := rfl
  unfold groupCost envelope at hit
  by_cases high : g/2-1 + S (d-1) g ≤ S d (g-1)
  · have lb := (Balance.minimum (by omega : 1 ≤ g-1) (xs:=(a+b)::(c+1)::xs) (d:=d)
      (by simp only [List.length_cons]; omega) (by simp only [List.sum_cons]; omega)).1
    change _ ≤ tri (a+b) + (tri (c+1) + mass xs) at lb
    have cap := Balance.graph_cap size total (by omega)
    exact .inl (by omega)
  have lb := (Balance.minimum (by omega : 1 ≤ g) (xs:=a::b::c::xs) (d:=d-1)
    (by simp only [List.length_cons]; omega) (by simp only [List.sum_cons]; omega)).1
  change _ ≤ tri a + (tri b + (tri c + mass xs)) at lb
  have cap := Balance.shadow_floor size total (by omega)
  omega

private theorem line_graph (hg : 3 ≤ g) (hd : 2 ≤ d) (ok : g/2-1 ≤ graphCredit g d) :
    ∃ x < d, 2*d + lineCost g d x ≤ envelope g d := by
  obtain ⟨xs,len,sum,v⟩ := Balance.largest (by omega : 2 ≤ g-1) d
  let x := first d (g-1)
  let z := second d (g-1)
  let a := x/2
  let b := (x+1)/2
  have split : a+b=x := by unfold a b; omega
  have hz : 1 ≤ z := by
    have e := Nat.div_add_mod d (g-1)
    by_cases zero : d/(g-1)=0
    · rw [zero,Nat.mul_zero] at e
      unfold z second
      split <;> omega
    unfold z second
    exact Nat.le_trans (Nat.one_le_iff_ne_zero.mpr zero) (Nat.le_add_right _ _)
  change x+xs.sum+z=d at sum
  change tri x + mass xs + tri z = _ at v
  change _ ≤ a*b+(z-1) at ok
  obtain ⟨c,hc⟩ : ∃ c, z=c+1 := ⟨z-1,by omega⟩
  rw [hc] at v sum ok
  have e := Balance.tri_sum a b
  rw [split] at e
  have t : tri (c+1) = tri c+c := rfl
  have le := line_minimum (by omega : xs.length+3=g)
    (by omega : a+b+xs.sum+(c+1)=d)
  rw [split] at le
  unfold groupCost at le
  rw [split] at le
  refine ⟨x,by omega,?_⟩
  unfold envelope
  omega

private theorem line_shadow (hg : 3 ≤ g) (hd : 1 ≤ d) (ok : shadowCost g d ≤ g/2-1) :
    ∃ x < d, 2*d + lineCost g d x ≤ envelope g d := by
  obtain ⟨xs,len,sum,v⟩ := Balance.smallest hg (d-1)
  let a := smallA (d-1) g
  let b := smallB (d-1) g
  let c := smallC (d-1) g
  change tri a + tri b + mass xs + tri c = _ at v
  change a+b+xs.sum+c=d-1 at sum
  change a*b+c ≤ _ at ok
  have le := line_minimum len (by omega : a+b+xs.sum+(c+1)=d)
  have e := Balance.tri_sum a b
  have t : tri (c+1) = tri c+c := rfl
  unfold groupCost at le
  refine ⟨a+b,by omega,?_⟩
  unfold envelope
  omega

theorem line_iff (hg : 3 ≤ g) (hd : 1 ≤ d) :
    (∃ x < d, 2*d + lineCost g d x ≤ envelope g d) ↔
      g/2-1 ≤ graphCredit g d ∨ shadowCost g d ≤ g/2-1 := by
  constructor
  · rintro ⟨x,hx,hit⟩
    obtain ⟨a,b,c,xs,size,_,total,e⟩ := line_attained hg hx
    rw [e] at hit
    exact group_necessary size total hit
  · intro h
    by_cases one : d=1
    · apply line_shadow hg hd
      subst d
      simp only [shadowCost,smallA,smallB,smallC,Nat.sub_self,Nat.zero_div,
        Nat.zero_mod,Nat.zero_mul]
      split <;> omega
    exact h.elim (line_graph hg (by omega)) (line_shadow hg hd)

theorem line_eq_iff (hg : 3 ≤ g) (hd : 1 ≤ d) :
    (∃ x < d, 2*d + lineCost g d x = envelope g d) ↔
      g/2-1 ≤ graphCredit g d ∨ shadowCost g d ≤ g/2-1 := by
  rw [← line_iff hg hd]
  constructor
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx,Nat.le_of_eq e⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨x,hx,Nat.le_antisymm e (joint_bound (by omega) hd (line_upper hg hx))⟩

private theorem small_certificate :
    ((List.range 37).all fun g =>
      (List.range (37-g)).all fun d =>
        decide (g < 3 ∨ d < 1 ∨ g/2-1 ≤ graphCredit g d ∨ shadowCost g d ≤ g/2-1))
          = true := by decide +kernel

/-- Up to n = 36 the one-dimensional estimate itself reaches the envelope. -/
theorem line_through_36 (hg : 3 ≤ g) (hd : 1 ≤ d) (hi : g+d ≤ 36) :
    ∃ x < d, 2*d + lineCost g d x = envelope g d := by
  apply (line_eq_iff hg hd).2
  have row := List.all_eq_true.mp small_certificate g (List.mem_range.mpr (by omega))
  have entry := List.all_eq_true.mp row d (List.mem_range.mpr (by omega))
  have e := of_decide_eq_true entry
  omega

/-- The first gap between the two estimates. The actual optimum here is
    constrained to {67,68}. -/
theorem first_line_gap :
    envelope 12 25 = 67 ∧ 2*25+lineCost 12 25 3 = 68 ∧
    (∀ x < 25, 68 ≤ 2*25 + lineCost 12 25 x) ∧
    Solvable 37 25 68 ∧ (∀ h, Solvable 37 25 h → 67 ≤ h) := by
  have cost : 2*25+lineCost 12 25 3 = 68 := by decide
  have val : envelope 12 25 = 67 := by decide
  refine ⟨val,cost,?_,?_,?_⟩
  · intro x hx
    apply Nat.le_of_not_lt
    intro small
    have h := (line_iff (g:=12) (d:=25) (by decide) (by decide)).1 ⟨x,hx,by omega⟩
    exact (by decide : ¬ (12/2-1 ≤ graphCredit 12 25 ∨ shadowCost 12 25 ≤ 12/2-1)) h
  · rw [←cost]
    exact line_upper (g:=12) (d:=25) (x:=3) (by decide) (by decide)
  intro h ok
  rw [←val]
  exact joint_bound (by decide) (by decide) ok

#print axioms line_minimum
#print axioms line_attained
#print axioms line_upper
#print axioms line_eq_iff
#print axioms line_through_36
#print axioms first_line_gap

end HHW.ExactPairs
