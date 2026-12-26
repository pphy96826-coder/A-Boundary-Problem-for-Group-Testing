import Lower.Base

namespace HHW.Lower.Kernel

/-- Place one item in each six-bit digit. -/
def one (a : Nat) : Nat := 1 <<< (6*a)

def pack : List Nat → Nat
  | [] => 0
  | a::xs => one a ||| pack xs

def diff (x y : Nat) := x ^^^ (x &&& y)

theorem pack_cons (a : Nat) (U : List Nat) : pack (a::U) = one a ||| pack U := rfl

theorem bit_one {a i : Nat} : (one a).testBit i = true ↔ 6*a = i := by
  rw [one, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]

theorem bit_pack_iff {X : List Nat} {i : Nat} :
    (pack X).testBit i = true ↔ ∃ a ∈ X, 6*a = i := by
  induction X with
  | nil => simp [pack]
  | cons a X ih =>
    rw [pack, Nat.testBit_or, Bool.or_eq_true, ih, bit_one]
    constructor
    · rintro (h | ⟨b, hb, e⟩)
      · exact ⟨a, List.mem_cons_self, h⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, e⟩
    · rintro ⟨b, hb, e⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inl e
      · exact .inr ⟨b, hb, e⟩

theorem bit_pack {X : List Nat} {a : Nat} :
    (pack X).testBit (6*a) = true ↔ a ∈ X := by
  simp [bit_pack_iff, Nat.mul_left_cancel_iff (by decide : 0 < 6)]

theorem pack_nil : pack [] = 0 := rfl

theorem pack_append (X Y : List Nat) : pack (X ++ Y) = pack X ||| pack Y := by
  induction X with
  | nil => simp [pack]
  | cons a X ih => simp [pack, ih, Nat.or_assoc]

theorem mem_pack {a : Nat} {U : List Nat} : a ∈ U ↔ pack U &&& one a ≠ 0 := by
  constructor
  · intro ha he
    have h : (pack U &&& one a).testBit (6*a) = true := by
      rw [Nat.testBit_and, Bool.and_eq_true, bit_one, bit_pack]
      exact ⟨ha, rfl⟩
    simp [he] at h
  · intro h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
    rw [Nat.testBit_and, Bool.and_eq_true, bit_one] at hi
    obtain ⟨hi, rfl⟩ := hi
    exact bit_pack.mp hi

theorem bit_diff {x y i : Nat} :
    (diff x y).testBit i = true ↔ x.testBit i = true ∧ ¬ y.testBit i = true := by
  rw [diff, Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem pack_avoid (U q : List Nat) : pack (avoid U q) = diff (pack U) (pack q) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, bit_diff, bit_pack_iff, bit_pack_iff]
  constructor
  · rintro ⟨a, h, rfl⟩
    obtain ⟨ha, hn⟩ := List.mem_filter.mp h
    exact ⟨⟨a, ha, rfl⟩, fun he => (of_decide_eq_true hn) (bit_pack.mp he)⟩
  · rintro ⟨⟨a, ha, rfl⟩, hq⟩
    exact ⟨a, List.mem_filter.mpr ⟨ha,
      decide_eq_true (fun h => hq (bit_pack.mpr h))⟩, rfl⟩

theorem pack_subset {X Y : List Nat} : (pack X &&& pack Y = pack X) ↔ X ⊆ Y := by
  constructor
  · intro he a ha
    have hb := bit_pack.mpr ha
    rw [← he, Nat.testBit_and, Bool.and_eq_true] at hb
    exact bit_pack.mp hb.2
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨And.left, fun hx => ⟨hx, ?_⟩⟩
    obtain ⟨a, ha, rfl⟩ := bit_pack_iff.mp hx
    exact bit_pack.mpr (h ha)

private theorem or_of_disjoint {x y : Nat} (h : x &&& y = 0) :
    x ||| y = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hi : (x ||| y) / 2 = x / 2 + y / 2 := by
      rw [Nat.or_div_two]
      apply ih (x / 2) (by omega)
      rw [← Nat.and_div_two, h]
    have hlo := Nat.and_mod_two_eq_one (a := x) (b := y)
    have hhi := Nat.or_mod_two_eq_one (a := x) (b := y)
    omega

private theorem pack_cons_add {a : Nat} {X : List Nat} (ha : a ∉ X) :
    pack (a :: X) = one a + pack X := by
  rw [pack]
  apply or_of_disjoint
  rw [Nat.and_comm]
  exact Decidable.byContradiction (fun h => ha (mem_pack.mpr h))

/-- In base 64 every digit contributes its value modulo 63. -/
theorem pack_mod {X : List Nat} (hx : X.Nodup) (hlen : X.length ≤ 27) :
    pack X % 63 = X.length := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    obtain ⟨ha, hX⟩ := List.nodup_cons.mp hx
    rw [List.length_cons] at hlen
    have hm : one a % 63 = 1 := by
      rw [one, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul, Nat.pow_mod,
          show 2^6 % 63 = 1 by rfl, Nat.one_pow]
    rw [pack_cons_add ha, Nat.add_mod, hm, ih hX (by omega), List.length_cons]
    omega

end HHW.Lower.Kernel
