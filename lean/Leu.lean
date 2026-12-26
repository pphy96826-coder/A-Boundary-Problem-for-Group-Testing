import Complete

/-!
# The shifted diagonal and the three comparisons at a moving boundary

For a fixed positive defect count d, let b be the last population size
where individual testing is optimal. The next such size is b+2 or b+3.
The smaller increment is detected equivalently by the cost at (b+2,d),
by a split into independent minimax problems, and by the costs of two
families carrying information about the first three items.
-/

namespace HHW.Leu

/-- Leu's Conjecture 3 holds at precisely the first seven positive indices. -/
theorem shifted_iff (d : Nat) (hd : 1 ≤ d) :
    M (3*d+2) d = 3*d ↔ d ≤ 7 := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro large
    have top := general_bound (n := 3*d+2) (d := d) (by omega)
    omega
  · intro small
    have v := small_band hd small (s := 2) (by decide)
    omega

/-- The lower of the two possible costs at b+2 detects a two-item increment. -/
theorem moving_shifted_iff (d : Nat) (hd : 1 ≤ d) :
    M (B d+2) d = B d-1 ↔ B (d+1) = B d+2 := by
  have := Profile.next2 hd
  have := (B_spec hd).1
  omega

/-- The split compares the sum of two separate minimax heights with the
    unrestricted minimax height. It makes no product-additivity assumption. -/
theorem moving_split_iff (d : Nat) (hd : 1 ≤ d) :
    M 3 1 + M (B d) d = M (B d+3) (d+1) ↔ B (d+1) = B d+2 := by
  have one : M 3 1 = 2 := M_individual.mpr last_one.2.1
  have atB := M_individual.mpr (B_spec hd).2.1
  have low := (B_spec hd).1
  have next : 1 ≤ d+1 := by omega
  rcases (Profile.jump hd).1 with eq | eq
  · have a := Profile.next1 next
    rw [eq] at a
    change M (B d+3) (d+1) = B d+2-1 at a
    omega
  · have a := M_individual.mpr (B_spec next).2.1
    rw [eq] at a
    omega

/-- With b+2 items and d defectives, the first three contain exactly one. -/
def fixed (d : Nat) : Nat → Prop :=
  Triple.product (fun x => x ∈ masks (B d-1) (d-1))

/-- The same triple is merely known to be positive. -/
def positive (d y : Nat) : Prop :=
  y ∈ masks (B d+2) d ∧ hit 7 y = true

open Lower Upper

/- Convert the positive continuation of a canonical first query from the
   list representation to the original mask representation. -/
private def labels (n x : Nat) := (List.range n).filter x.testBit

private theorem labels_length (n x : Nat) : (labels n x).length = wt n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have tail : x.testBit ∘ Nat.succ = (x / 2).testBit :=
      funext (fun i => Nat.testBit_succ x i)
    have low : x % 2 = (x.testBit 0).toNat := by
      rw [Nat.toNat_testBit, Nat.pow_zero, Nat.div_one]
    unfold labels at ih ⊢
    rw [List.range_succ_eq_map, List.filter_cons, List.filter_map, tail, wt, low]
    cases x.testBit 0 <;> simp [ih, Nat.add_comm]

private theorem labels_mem {x n : Nat} (hx : x < 2^n) (i : Nat) :
    i ∈ labels n x ↔ x.testBit i = true := by
  rw [labels, List.mem_filter, List.mem_range]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  exact Nat.lt_of_not_ge fun hn =>
    Nat.not_lt_of_ge (Nat.ge_two_pow_of_testBit hi)
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) hn))

private def query : List Nat → Nat
  | [] => 0
  | a :: q => 2^a ||| query q

private theorem query_bit (q : List Nat) (i : Nat) :
    (query q).testBit i = true ↔ i ∈ q := by
  induction q with
  | nil => simp [query]
  | cons a q ih =>
    rw [query, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := a)]

private theorem labels_touch {x n : Nat} (hx : x < 2^n) (q : List Nat) :
    Touch q (labels n x) ↔ hit (query q) x = true := by
  rw [hit, bne_iff_ne]
  constructor
  · rintro ⟨i, hi, hq⟩ he
    have bit : (query q &&& x).testBit i = true := by
      rw [Nat.testBit_and, Bool.and_eq_true, query_bit, ← labels_mem hx]
      exact ⟨hq, hi⟩
    simp [he] at bit
  · intro ne
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero ne
    rw [Nat.testBit_and, Bool.and_eq_true, query_bit, ← labels_mem hx] at hi
    exact ⟨i, hi.2, hi.1⟩

private theorem replay {n h : Nat} {P : List Nat → Prop} {R : Nat → Prop}
    (s : Tree h P) (emb : ∀ x, R x → x < 2^n ∧ P (labels n x)) : Can h R := by
  induction s generalizing R with
  | leaf one =>
    apply Can.leaf
    intro x y hx hy
    obtain ⟨bx, px⟩ := emb x hx
    obtain ⟨by', py⟩ := emb y hy
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, ← labels_mem bx, ← labels_mem by']
    exact (one _ _ px py).mem_iff
  | ask q _ _ no yes =>
    apply Can.ask (query q)
    · apply no
      rintro x ⟨hx, eq⟩
      obtain ⟨bd, px⟩ := emb x hx
      exact ⟨bd, px, fun ht => Bool.eq_false_iff.mp eq ((labels_touch bd q).mp ht)⟩
    · apply yes
      rintro x ⟨hx, eq⟩
      obtain ⟨bd, px⟩ := emb x hx
      exact ⟨bd, px, (labels_touch bd q).mpr eq⟩

private theorem replay_triple {d h : Nat}
    (s : Solve h (List.range (B d+2)) d [[0,1,2]]) : Can h (positive d) := by
  apply replay (n := B d+2) s
  rintro x ⟨mem, hit7⟩
  obtain ⟨bd, count⟩ := mem_masks_iff_bits.mp mem
  refine ⟨bd, List.Pairwise.filter _ List.nodup_range, ?_, ?_, ?_⟩
  · exact fun i hi => (List.mem_filter.mp hi).1
  · rw [labels_length, wt_eq_count, count]
  · intro p hp
    rw [List.mem_singleton.mp hp, labels_touch bd]
    exact hit7

/-- A root with fewer than three items would already have an impossible
    negative continuation. Canonicalization places items 0,1,2 in the
    remaining roots, whose positive branches therefore solve our family. -/
private theorem positive_of_short {d : Nat} (hd : 2 ≤ d)
    (short : M (B d+2) d = B d-1) : Can (B d-2) (positive d) := by
  have db := (B_bounds (d := d) (by omega)).1
  have s : Solvable (B d+2) d (B d-2+1) := M_le_iff.mp (by omega)
  obtain ⟨q, sub, t⟩ := first_split (ofSolvable s)
  obtain ⟨r, _, canon, split⟩ := canonical_split List.nodup_range sub t
  have two : 2 ∈ List.range (B d+2) := List.mem_range.mpr (by omega)
  by_cases h2 : 2 ∈ r
  · have h0 := canon 0 (List.mem_range.mpr (by omega)) 2 two (by decide) (by simp) h2
    have h1 := canon 1 (List.mem_range.mpr (by omega)) 2 two (by decide) (by simp) h2
    apply replay_triple
    apply split.pos
    simp [List.cons_subset, h0, h1, h2]
  · exfalso
    apply (B_spec (d := d) (by omega)).2.1.2 (B d-2) (by omega)
    apply toSolvable
    apply renameSolve (fun i => i+2) _ _ (by simp) split.1
    · exact List.pairwise_map.mpr (List.nodup_range.imp (fun ne eq => ne (by omega)))
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
      have inside : i+2 ∈ List.range (B d+2) :=
        List.mem_range.mpr (Nat.add_lt_add_right (List.mem_range.mp hi) 2)
      refine List.mem_filter.mpr ⟨inside, decide_eq_true ?_⟩
      intro hr
      by_cases iz : i = 0
      · subst i
        exact h2 hr
      · exact h2 (canon 2 two _ inside (by omega) (by simp) hr)

private theorem separate (n x : Nat) :
    wt (n+3) x = wt 3 (x%8) + wt n (x/8) := by
  rw [wt, wt, wt]
  conv => rhs; lhs; rw [wt, wt, wt, wt]
  rw [show x / 2 / 2 / 2 = x / 8 by omega]
  omega

theorem fixed_subset {d y : Nat} (hd : 2 ≤ d) (hy : fixed d y) : positive d y := by
  have db := (B_bounds (d := d) (by omega)).1
  rcases hy with ⟨a, x, ha, hx, rfl⟩
  obtain ⟨ab, aw⟩ := mem_masks_iff_bits.mp ha
  obtain ⟨xb, xw⟩ := mem_masks_iff_bits.mp hx
  rw [← wt_eq_count] at aw xw
  constructor
  · apply mem_masks_iff_bits.mpr
    rw [← wt_eq_count, show B d+2 = B d-1+3 by omega, Nat.pow_add, separate]
    rw [show (8*x+a)%8 = a by omega, show (8*x+a)/8 = x by omega, aw, xw]
    constructor <;> omega
  · have nn : a ≠ 0 := by
      intro e
      subst a
      exact (by decide : wt 3 0 ≠ 1) aw
    change (2^3-1 &&& (8*x+a) != 0) = true
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, bne_iff_ne]
    omega

private theorem restrict {P R : Nat → Prop} {h : Nat}
    (tree : Can h R) (incl : ∀ x, P x → R x) : Can h P := by
  induction tree generalizing P with
  | leaf one => exact .leaf fun x y hx hy => one x y (incl x hx) (incl y hy)
  | ask p _ _ no yes =>
    exact .ask p (no fun x hx => ⟨incl x hx.1, hx.2⟩)
      (yes fun x hx => ⟨incl x hx.1, hx.2⟩)

/-- Even with exactly one defective in the triple, the first query touching
    it can be saved in a simulation on the other b-1 items. -/
theorem fixed_lower {d h : Nat} (hd : 2 ≤ d) (tree : Can h (fixed d)) :
    B d-2 ≤ h := by
  have db := (B_bounds (d := d) (by omega)).1
  have outer : Solvable (B d-1) (d-1) (h-1) := (Triple.save tree (fun _ hy => hy)).1
  have opt : IndividualOptimal (B d-1+1) (d-1+1) := by
    rw [show B d-1+1 = B d by omega, show d-1+1 = d by omega]
    exact (B_spec (by omega)).2.1
  apply Nat.le_of_not_gt
  intro small
  exact (individual_pair_iff (by omega) (by omega)).mp opt
    (outer.weaken_height (by omega))

private theorem shift_hit (q x : Nat) : hit (q*8) x = hit q (x/8) := by
  have hi := Nat.and_div_two_pow (a := q*8) (b := x) (n := 3)
  have lo := Nat.and_mod_two_pow (a := q*8) (b := x) (n := 3)
  rw [show 2^3 = 8 by decide, show q*8/8 = q by omega] at hi
  rw [show 2^3 = 8 by decide, Nat.mul_mod_left, Nat.zero_and] at lo
  apply Bool.eq_iff_iff.mpr
  simp only [hit, bne_iff_ne]
  omega

private theorem prepend_three {P R : Nat → Prop} {h : Nat}
    (tree : Can h P) (inc : ∀ x, R x → x%8 = 0 ∧ P (x/8)) : Can h R := by
  induction tree generalizing R with
  | leaf one =>
    apply Can.leaf
    intro x y hx hy
    obtain ⟨lx, px⟩ := inc x hx
    obtain ⟨ly, py⟩ := inc y hy
    have := one _ _ px py
    omega
  | ask q _ _ no yes =>
    apply Can.ask (q*8)
    · apply no
      rintro x ⟨hx, ans⟩
      exact ⟨(inc x hx).1, (inc x hx).2, (shift_hit q x).symm.trans ans⟩
    · apply yes
      rintro x ⟨hx, ans⟩
      exact ⟨(inc x hx).1, (inc x hx).2, (shift_hit q x).symm.trans ans⟩

/-- Start by asking the triple. After a negative answer, identify the
    remaining b-1 items by individual tests. -/
private theorem short_of_positive {d : Nat} (hd : 2 ≤ d)
    (pos : Can (B d-2) (positive d)) : M (B d+2) d = B d-1 := by
  have db := (B_bounds (d := d) (by omega)).1
  have solve : Solvable (B d+2) d (B d-2+1) := by
    apply Can.ask 7
    · apply prepend_three (individual (B d-1) d)
      rintro x ⟨mem, miss⟩
      have low : x%8 = 0 := by
        change (2^3-1 &&& x != 0) = false at miss
        rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, bne_eq_false_iff_eq] at miss
        exact miss
      obtain ⟨bd, count⟩ := mem_masks_iff_bits.mp mem
      rw [← wt_eq_count, show B d+2 = B d-1+3 by omega, separate, low,
        show wt 3 0 = 0 by decide, Nat.zero_add] at count
      rw [show B d+2 = B d-1+3 by omega, Nat.pow_add] at bd
      refine ⟨low, mem_masks_iff_bits.mpr ⟨?_, ?_⟩⟩
      · exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr bd
      · exact (wt_eq_count _ _).symm.trans count
    · exact pos
  have upper := M_le_iff.mpr solve
  have lower := M_le_iff.mpr (down_n (n := B d+1) (minimax (B d+2) d).1)
  have one := Profile.next1 (d := d) (by omega)
  omega

/-- The two-item increment is equivalent to the existence of a continuation
    of height b-2 when the initial triple is known positive. -/
theorem positive_iff (d : Nat) (hd : 2 ≤ d) :
    Can (B d-2) (positive d) ↔ B (d+1) = B d+2 :=
  (Iff.intro (short_of_positive hd) (positive_of_short hd)).trans
    (moving_shifted_iff d (by omega))

/-- At a two-item increment, knowing the exact count in the triple saves
    no tests. Conversely, these two exact costs force that increment. -/
theorem moving_triple_iff (d : Nat) (hd : 2 ≤ d) :
    (Triple.cost (fixed d) (B d-2) ∧ Triple.cost (positive d) (B d-2)) ↔
      B (d+1) = B d+2 := by
  constructor
  · exact fun h => (positive_iff d hd).mp h.2.1
  · intro jump
    have pos := (positive_iff d hd).mpr jump
    have sub : ∀ x, fixed d x → positive d x := fun _ hx => fixed_subset hd hx
    have hard : ∀ k < B d-2, ¬ Can k (fixed d) :=
      fun _ lt t => Nat.not_lt_of_ge (fixed_lower hd t) lt
    exact ⟨⟨restrict pos sub, hard⟩, pos, fun k lt t => hard k lt (restrict t sub)⟩

#print axioms shifted_iff
#print axioms moving_shifted_iff
#print axioms moving_split_iff
#print axioms positive_iff
#print axioms moving_triple_iff

end HHW.Leu
