import Arithmetic

namespace HHW.Triple

/-- Exactly one bad item in the low three positions, with independent
    information P about the remaining items. -/
def product (P : Nat → Prop) (y : Nat) : Prop :=
  ∃ a x, a ∈ masks 3 1 ∧ P x ∧ y = 8*x+a

/-- A positive triple may contain one, two, or three bad items. -/
def positive (y : Nat) : Prop := y ∈ masks 26 8 ∧ hit 7 y = true

private theorem hit_join (q x : Nat) {a : Nat} (ha : a < 8) :
    hit q (8*x+a) = (hit (q/8) x || hit q a) := by
  have high := Nat.and_div_two_pow (a := q) (b := 8*x+a) (n := 3)
  have low := Nat.and_mod_two_pow (a := q) (b := 8*x+a) (n := 3)
  have low' := Nat.and_mod_two_pow (a := q) (b := a) (n := 3)
  rw [show 2^3 = 8 by decide, show (8*x+a)/8 = x by omega] at high
  rw [show 2^3 = 8 by decide, show (8*x+a)%8 = a by omega] at low
  rw [show 2^3 = 8 by decide, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right ha),
    Nat.mod_eq_of_lt ha] at low'
  rw [← low'] at low
  apply Bool.eq_iff_iff.mpr
  simp only [hit, bne_iff_ne, Bool.or_eq_true]
  omega

private theorem simulate {P R : Nat → Prop} {h a : Nat} (tree : Can h R)
    (ha : a < 8) (incl : ∀ x, P x → R (8*x+a)) : Can h P := by
  induction tree generalizing P with
  | leaf one =>
    apply Can.leaf
    intro x y hx hy
    have := one _ _ (incl x hx) (incl y hy)
    omega
  | @ask h R q _ _ no yes =>
    cases e : hit q a with
    | true =>
      apply Can.weaken_height (h := h) _ (Nat.le_succ _)
      apply yes
      exact fun x hx => ⟨incl x hx, by simp [hit_join _ _ ha, e]⟩
    | false =>
      apply Can.ask (q/8)
      · apply no
        exact fun x hx => ⟨incl x hx.1, by simp [hit_join _ _ ha, hx.2, e]⟩
      · apply yes
        exact fun x hx => ⟨incl x hx.1, by simp [hit_join _ _ ha, hx.2, e]⟩

/-- The first question touching the triple is answered positively by choosing
    a tested item as the bad one. A path that never touches the triple cannot
    distinguish the three placements. -/
theorem save {P R : Nat → Prop} {h : Nat} (tree : Can h R)
    (subset : ∀ y, product P y → R y) :
    Can (h-1) P ∧ (h = 0 → ∀ x, ¬ P x) := by
  induction tree generalizing P with
  | leaf one =>
    have empty : ∀ x, ¬ P x := by
      intro x hx
      have := one _ _ (subset _ ⟨1, x, by decide, hx, rfl⟩)
        (subset _ ⟨2, x, by decide, hx, rfl⟩)
      omega
    exact ⟨.leaf fun x _ hx _ => False.elim (empty x hx), fun _ => empty⟩
  | @ask h R q _ y no yes =>
    refine ⟨?_, by simp⟩
    by_cases touches : ∃ a ∈ masks 3 1, hit q a = true
    · obtain ⟨a, ha, eq⟩ := touches
      have bd : a < 8 := (mem_masks_iff_bits.mp ha).1
      exact simulate y bd fun x hx =>
        ⟨subset _ ⟨a,x,ha,hx,rfl⟩, by simp [hit_join _ _ bd, eq]⟩
    · have resp (b : Bool) (z : Nat) (hz : product (fun x => P x ∧ hit (q/8) x = b) z) :
          R z ∧ hit q z = b := by
        obtain ⟨a, x, ha, ⟨hx, hb⟩, rfl⟩ := hz
        have miss : hit q a = false := Bool.eq_false_iff.mpr (fun hm => touches ⟨_,ha,hm⟩)
        exact ⟨subset _ ⟨a,x,ha,hx,rfl⟩, by
          rw [hit_join _ _ (show a < 8 from (mem_masks_iff_bits.mp ha).1), miss, hb]
          simp⟩
      have lo := no (resp false)
      have hi := yes (resp true)
      cases h with
      | zero =>
        apply Can.leaf
        intro x _ hx _
        cases e : hit (q/8) x with
        | false => exact False.elim (lo.2 rfl _ ⟨hx,e⟩)
        | true => exact False.elim (hi.2 rfl _ ⟨hx,e⟩)
      | succ h => exact Can.ask (q/8) lo.1 hi.1

private theorem restrict {P R : Nat → Prop} {h : Nat} (tree : Can h R)
    (incl : ∀ x, P x → R x) : Can h P := by
  induction tree generalizing P with
  | leaf one => exact .leaf fun x y hx hy => one x y (incl x hx) (incl y hy)
  | ask p _ _ no yes =>
    exact .ask p (no fun x hx => ⟨incl x hx.1, hx.2⟩)
      (yes fun x hx => ⟨incl x hx.1, hx.2⟩)

open Upper

/-- This is the positive continuation of the root of the certified tree. -/
theorem positive_upper : Can 22 positive := by
  apply restrict Cert.b621
  rintro y ⟨hy, hit7⟩
  obtain ⟨bd, count⟩ := mem_masks_iff_bits.mp hy
  exact ⟨bd, by
    change y &&& (2^26-1) = y
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bd],
    (wt_eq_count _ _).trans count, by simpa using hit7⟩

def fixed := product (fun x => x ∈ masks 23 7)

private theorem combine {x a : Nat} (ha : a < 8) :
    wt 26 (8*x+a) = wt 3 a + wt 23 x := by
  rw [wt, wt, wt]
  conv => rhs; lhs; rw [wt, wt, wt, wt]
  have e : (8*x+a)/2/2/2 = x := by omega
  rw [e]
  omega

theorem subset {y : Nat} (hy : fixed y) : positive y := by
  rcases hy with ⟨a, x, ha, hx, rfl⟩
  obtain ⟨ab, aw⟩ := mem_masks_iff_bits.mp ha
  obtain ⟨xb, xw⟩ := mem_masks_iff_bits.mp hx
  rw [← wt_eq_count] at aw xw
  constructor
  · apply mem_masks_iff_bits.mpr
    rw [← wt_eq_count, combine ab, aw, xw]
    exact ⟨by omega, rfl⟩
  · have nn : a ≠ 0 := by
      intro e
      subst a
      exact (by decide : wt 3 0 ≠ 1) aw
    change (2^3-1 &&& (8*x+a) != 0) = true
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, bne_iff_ne]
    omega

def cost (P : Nat → Prop) (h : Nat) := Can h P ∧ ∀ k < h, ¬ Can k P

/-- In this instance, knowing the exact number in the triple does
    not save a test compared with knowing only a positive answer. -/
theorem equal_cost (small : ¬ Solvable 23 7 20) :
    cost fixed 22 ∧ cost positive 22 := by
  have no (k : Nat) (lt : k < 22) (s : Can k fixed) : False := by
    have lower : Solvable 23 7 (k-1) := (save s (fun _ hy => hy)).1
    exact small (lower.weaken_height (by omega))
  exact ⟨⟨restrict positive_upper (fun _ hy => subset hy), no⟩,
    positive_upper, fun k lt s => no k lt (restrict s (fun _ hy => subset hy))⟩

end HHW.Triple
