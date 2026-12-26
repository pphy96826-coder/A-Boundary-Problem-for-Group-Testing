import Upper.Bits

namespace HHW.Upper

/-! A leaf certificate proposes a mask w of weight d. To prove uniqueness,
we rule out hitting every positive pool and also hitting the part of u
outside w. Only set bits of a positive pool are tried. -/

private def dropBit (m : Nat) := m &&& (m - 1)

/-- Isolate the least significant set bit of a nonzero natural number. -/
private theorem low_pow {m : Nat} (nz : m ≠ 0) :
    ∃ i, diff m (m - 1) = 2^i := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · obtain ⟨i, hi⟩ := ih (m/2) (by omega) (by omega)
      refine ⟨i+1, Nat.eq_of_testBit_eq ?_⟩
      intro j
      rw [bit_diff, Nat.testBit_two_pow]
      cases j with
      | zero => simp [he]
      | succ j =>
        have lower := congrArg (fun a : Nat => a.testBit j) hi
        simp only [bit_diff, Nat.testBit_two_pow] at lower
        simp only [Nat.testBit_succ,
          show (m-1)/2 = m/2-1 by omega, Nat.succ.injEq, lower]
    · refine ⟨0, Nat.eq_of_testBit_eq ?_⟩
      intro j
      rw [bit_diff, Nat.testBit_two_pow]
      cases j with
      | zero =>
        simp only [Nat.testBit_zero,
          ho, show (m-1)%2 = 0 by omega]
        rfl
      | succ j =>
        simp only [Nat.testBit_succ,
          show (m-1)/2 = m/2 by omega]
        cases (m/2).testBit j <;> rfl

private theorem dropBit_spec {m : Nat} (nz : m ≠ 0) :
    ∃ i, m.testBit i = true ∧ m ^^^ dropBit m = 2^i ∧ dropBit m = diff m (2^i) := by
  obtain ⟨i, hi⟩ := low_pow nz
  refine ⟨i, ?_, hi, ?_⟩
  · have hbit := congrArg (fun a : Nat => a.testBit i) hi
    simp only [bit_diff, Nat.testBit_two_pow, decide_true, Bool.and_eq_true] at hbit
    exact hbit.1
  · rw [← hi]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [dropBit, Nat.testBit_and, bit_diff, bit_diff]
    cases m.testBit j <;> cases (m-1).testBit j <;> rfl

/-- A sparse weight check takes d iterations, regardless of the bit positions. -/
private def hasWeight : Nat → Nat → Bool
  | 0, m => m == 0
  | d+1, m => m != 0 && hasWeight d (dropBit m)

private theorem hasWeight_sound {b m d : Nat}
    (bd : m < 2^b) (ok : hasWeight d m = true) : wt b m = d := by
  induction d generalizing m with
  | zero =>
    have : m = 0 := eq_of_beq ok
    subst m
    clear bd ok
    induction b <;> simp [wt, *]
  | succ d ih =>
    rw [hasWeight, Bool.and_eq_true, bne_iff_ne] at ok
    obtain ⟨i, hi, _, eq⟩ := dropBit_spec ok.1
    have ht : wt b (dropBit m) = d := ih (Nat.lt_of_le_of_lt Nat.and_le_left bd) ok.2
    rw [← wt_erase bd hi, ← eq, ht]

/-- Try a predicate on all singleton bits in m. Running out of fuel
before the mask is exhausted rejects the certificate. -/
private def allBits (f : Nat → Bool) : Nat → Nat → Bool
  | 0, m => m == 0
  | k+1, m =>
    if m = 0 then true
    else f (m ^^^ dropBit m) && allBits f k (dropBit m)

private theorem allBits_sound {f : Nat → Bool} {k m j : Nat}
    (ok : allBits f k m = true) (hj : m.testBit j = true) :
    f (2^j) = true := by
  have nz : m ≠ 0 := by intro h; simp [h] at hj
  induction k generalizing m with
  | zero => exact False.elim (nz (eq_of_beq ok))
  | succ k ih =>
    rw [allBits, if_neg nz, Bool.and_eq_true] at ok
    obtain ⟨i, _, hi, hd⟩ := dropBit_spec nz
    by_cases e : i = j
    · rw [hi, e] at ok
      exact ok.1
    · have bit : (dropBit m).testBit j = true := by
        rw [hd, bit_diff, Nat.testBit_two_pow, hj, decide_eq_false e]
        rfl
      exact ih ok.2 bit (by intro h; simp [h] at bit)

private theorem hit_some {p x : Nat} :
    hit p x = true ↔ ∃ j, p.testBit j = true ∧ x.testBit j = true := by
  rw [hit, bne_iff_ne]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
    exact ⟨j, by simpa only [Nat.testBit_and, Bool.and_eq_true] using hj⟩
  · rintro ⟨j, hp, hx⟩ h
    have : (p &&& x).testBit j = true := by simp [hp, hx]
    simp [h] at this

private theorem erased_lt {b x : Nat} (bd : x < 2^b) (q : Nat) :
    diff x q < 2^b :=
  Nat.xor_lt_two_pow bd (Nat.lt_of_le_of_lt Nat.and_le_left bd)

private theorem wt_one {b x : Nat} (bd : x < 2^b) (hx : wt b x = 1) :
    ∃ j, x = 2^j := by
  have nz : x ≠ 0 := by
    intro he
    have : wt b 0 = 0 := by clear bd hx; induction b <;> simp [wt, *]
    simp [he, this] at hx
  obtain ⟨j, hj, low, rest⟩ := dropBit_spec nz
  have empty := wt_zero (erased_lt bd (2^j))
    (Nat.succ.inj ((wt_erase bd hj).trans hx))
  rw [rest, empty, Nat.xor_zero] at low
  exact ⟨j, low⟩

/-- For one remaining item, intersect all unhit pools. -/
private def emptyMeet : Nat → List Nat → Bool
  | u, [] => u == 0
  | u, p :: ps => emptyMeet (u &&& p) ps

private theorem emptyMeet_sound {u j : Nat} {ps : List Nat}
    (ok : emptyMeet u ps = true) (hu : u.testBit j = true)
    (hp : ∀ p ∈ ps, hit p (2^j) = true) : False := by
  induction ps generalizing u with
  | nil =>
    have : u = 0 := eq_of_beq ok
    simp [this] at hu
  | cons p ps ih =>
    obtain ⟨i, hi, hj⟩ := hit_some.mp (hp p (.head ps))
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj
    subst i
    exact ih ok (by simp [hu, hi]) (fun p' h => hp p' (.tail p h))

/-- Pick a bit of the first pool. Keep just the pools it did not hit.
    We keep the same support u because every remaining pool is
    disjoint from the chosen bit. -/
private def reject (b u : Nat) : Nat → List Nat → Bool
  | 0, ps => !ps.isEmpty
  | d+1, ps =>
    if d = 0 then emptyMeet u ps
    else match ps with
      | [] => false
      | p :: tail =>
        allBits (fun q => reject b u d (tail.filter (fun r => (r &&& q) == 0))) b (u &&& p)

private theorem reject_sound {b u d x : Nat} {ps : List Nat}
    (ok : reject b u d ps = true) (hx : legal b u d ps x) : False := by
  induction d generalizing x ps with
  | zero =>
    obtain ⟨bd, _, wtX, hp⟩ := hx
    cases ps with
    | nil => contradiction
    | cons p ps => simpa [hit, wt_zero bd wtX] using hp p (.head ps)
  | succ d ih =>
    obtain ⟨bd, sx, wtX, hp⟩ := hx
    rw [reject.eq_def] at ok
    dsimp only at ok
    by_cases zero : d = 0
    · rw [if_pos zero] at ok
      rw [zero] at wtX
      obtain ⟨j, rfl⟩ := wt_one bd wtX
      exact emptyMeet_sound (j := j) ok
        (sub_bits.mp sx j (by rw [Nat.testBit_two_pow]; simp)) hp
    rw [if_neg zero] at ok
    cases ps with
    | nil => contradiction
    | cons p tail =>
      obtain ⟨j, hj, hxj⟩ := hit_some.mp (hp p (.head tail))
      have hu : (u &&& p).testBit j = true := by simp [sub_bits.mp sx j hxj, hj]
      dsimp only at ok
      have smaller := allBits_sound ok hu
      apply ih smaller (x := diff x (2^j))
      refine ⟨erased_lt bd _, sub_bits.mpr ?_, Nat.succ.inj ((wt_erase bd hxj).trans wtX), ?_⟩
      · intro i hi
        rw [bit_diff, Bool.and_eq_true] at hi
        exact sub_bits.mp sx i hi.1
      · intro r hr
        obtain ⟨mem, empty⟩ := List.mem_filter.mp hr
        obtain ⟨i, hr', hi⟩ := hit_some.mp (hp r (.tail p mem))
        have notin : (2^j : Nat).testBit i = false := by
          have hzero : r &&& 2^j = 0 := eq_of_beq empty
          have hbit := congrArg (fun n : Nat => n.testBit i) hzero
          simpa only [Nat.testBit_and, hr', Bool.true_and, Nat.zero_testBit] using hbit
        apply hit_some.mpr
        exact ⟨i, hr', by rw [bit_diff, hi, notin]; rfl⟩

/-- Reject every alternative differing from the proposed d-element answer. -/
def unique (b u d : Nat) (ps : List Nat) (w : Nat) : Bool :=
  decide (w < 2^b) && hasWeight d w && reject b u d (ps ++ [diff u w])

theorem unique_sound {b u d h : Nat} {ps : List Nat} {w : Nat}
    (ok : unique b u d ps w = true) : goal b u d h ps := by
  simp only [unique, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨bd, hw⟩, rejected⟩ := ok
  have only : ∀ x, legal b u d ps x → x = w := by
    rintro x ⟨hx, sx, wtX, hp⟩
    apply sub_eq bd _ (wtX.trans (hasWeight_sound bd hw).symm)
    apply sub_bits.mpr
    intro j hj
    cases e : w.testBit j with
    | true => rfl
    | false =>
      exfalso
      apply reject_sound rejected (x := x)
      refine ⟨hx, sx, wtX, ?_⟩
      intro r hr
      rcases List.mem_append.mp hr with hmem | hmem
      · exact hp r hmem
      · obtain rfl := List.mem_singleton.mp hmem
        exact hit_some.mpr ⟨j, by rw [bit_diff, sub_bits.mp sx j hj, e]; rfl, hj⟩
  exact Can.leaf (fun x y hx hy => (only x hx).trans (only y hy).symm)

end HHW.Upper
