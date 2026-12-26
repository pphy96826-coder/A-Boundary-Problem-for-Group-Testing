import Upper.Base

namespace HHW.Upper

/- First solve the problem on n consecutive positions. At a pair test, the
   quantity n + 3*d drops by two on the one-test branch and by four on the
   two-test branch. No finite certificate is needed for this bound. -/
private theorem consecutive (n d h : Nat)
    (cost : n ≤ h+1 ∨ n + 3*d ≤ 2*h+3 ∨ d = 0) :
    ∃ t, t ≤ h ∧ Solvable n d t := by
  induction n using Nat.strongRecOn generalizing d h with
  | ind n ih =>
    by_cases short : n ≤ h+1
    · exact ⟨n-1, by omega, individual n d⟩
    cases d with
    | zero =>
      refine ⟨0, Nat.zero_le _, Can.leaf ?_⟩
      intro x y hx hy
      cases n <;> simp [masks] at hx hy <;> exact hx.trans hy.symm
    | succ d =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
      obtain ⟨t, ht, neg⟩ := ih m (by omega) (d+1) (h-1) (by omega)
      obtain ⟨u, hu, pos⟩ := ih (m+1) (by omega) d (h-2) (by omega)
      exact ⟨max (t+1) (u+2), by omega, pair_step neg pos⟩

/- Compress the positions selected by u, in increasing order. Spreading a
   query in the reverse direction preserves its answer on every input. -/
private def pack : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | b+1, u, x =>
    let y := pack b (u/2) (x/2)
    if u % 2 = 0 then y else 2*y + x%2

private def spread : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | b+1, u, q =>
    if u % 2 = 0 then 2 * spread b (u/2) q
    else 2 * spread b (u/2) (q/2) + q%2

private theorem subTail {x u : Nat} (s : sub x u) : sub (x/2) (u/2) := by
  unfold sub
  rw [← Nat.and_div_two, s]

private theorem subLow {x u : Nat} (s : sub x u) (zero : u % 2 = 0) :
    x % 2 = 0 := by
  have low := Nat.and_mod_two_eq_one (a := x) (b := u)
  rw [s] at low
  omega

private theorem unpack {b u x : Nat} (bd : u < 2^b) (s : sub x u) :
    spread b u (pack b u x) = x := by
  induction b generalizing u x with
  | zero =>
    have le : x ≤ u := s ▸ (Nat.and_le_right (n := x) (m := u))
    simp only [spread]
    omega
  | succ b ih =>
    rw [Nat.pow_succ] at bd
    have tail := ih (by omega : u/2 < 2^b) (subTail s)
    rw [spread, pack]
    by_cases low : u % 2 = 0
    · simp only [if_pos low, tail]
      have := subLow s low
      omega
    · have half (a c : Nat) : (2*a + c%2) / 2 = a := by omega
      simp only [if_neg low, half, tail]
      omega

private theorem consMask {y n d : Nat} (hy : y ∈ masks n d) (x : Nat) :
    2*y + x%2 ∈ masks (1+n) (x%2+d) := by
  obtain ⟨xs, rfl, rfl, rfl⟩ := mem_masks_iff.mp hy
  apply mem_masks_iff.mpr
  rcases Nat.mod_two_eq_zero_or_one x with low | low <;> rw [low]
  · exact ⟨false :: xs, by simp [Nat.add_comm], by simp, rfl⟩
  · exact ⟨true :: xs, by simp [Nat.add_comm], by simp [Nat.add_comm], rfl⟩

private theorem packMem (b : Nat) {u x : Nat} (s : sub x u) :
    pack b u x ∈ masks (wt b u) (wt b x) := by
  induction b generalizing u x with
  | zero => simp [pack, wt, masks]
  | succ b ih =>
    have tail := ih (subTail s)
    rw [pack, wt, wt]
    rcases Nat.mod_two_eq_zero_or_one u with low | low
    · simpa only [low, subLow s low, Nat.zero_add, if_true] using tail
    · simpa only [low, Nat.one_ne_zero, if_false] using consMask tail x

private theorem hitSplit (q x : Nat) : hit q x = true ↔
    (q%2 = 1 ∧ x%2 = 1) ∨ hit (q/2) (x/2) = true := by
  simp only [hit, bne_iff_ne, ← Nat.and_mod_two_eq_one, ← Nat.and_div_two]
  omega

private theorem hitSpread (b u q x : Nat) :
    hit (spread b u q) x = hit q (pack b u x) := by
  induction b generalizing u q x with
  | zero => simp [spread, pack, hit]
  | succ b ih =>
    rw [spread, pack]
    apply Bool.eq_iff_iff.mpr
    by_cases low : u % 2 = 0
    · simp only [if_pos low]
      rw [hitSplit, ← ih]
      have half (a : Nat) : 2*a / 2 = a := by omega
      have even (a : Nat) : 2*a % 2 ≠ 1 := by omega
      simp only [half, even, false_and, false_or]
    · simp only [if_neg low]
      rw [hitSplit, hitSplit q]
      have half (a c : Nat) : (2*a + c%2) / 2 = a := by omega
      have rem (a c : Nat) : (2*a + c%2) % 2 = c%2 := by omega
      rw [half, half, ih, rem, rem]

private theorem replay {P R : Nat → Prop} {b u t h : Nat}
    (tree : Can t P) (budget : t ≤ h) (bd : u < 2^b)
    (incl : ∀ x, R x → sub x u ∧ P (pack b u x)) : Can h R := by
  induction tree generalizing R h with
  | leaf one =>
    apply Can.leaf
    intro x y hx hy
    obtain ⟨sx, px⟩ := incl x hx
    obtain ⟨sy, py⟩ := incl y hy
    exact (unpack bd sx).symm.trans
      ((congrArg (spread b u) (one _ _ px py)).trans (unpack bd sy))
  | ask q _ _ no yes =>
    cases h with
    | zero => omega
    | succ h =>
      apply Can.ask (spread b u q)
      · apply no (Nat.le_of_succ_le_succ budget)
        rintro x ⟨hx, ans⟩
        exact ⟨(incl x hx).1, (incl x hx).2, (hitSpread b u q x).symm.trans ans⟩
      · apply yes (Nat.le_of_succ_le_succ budget)
        rintro x ⟨hx, ans⟩
        exact ⟨(incl x hx).1, (incl x hx).2, (hitSpread b u q x).symm.trans ans⟩

/-- The residual support and the known defect count suffice for these cases.
    Previous positive answers can only restrict the family further. -/
theorem cheap {b u d h : Nat} {ps : List Nat} (bd : u < 2^b)
    (cost : wt b u ≤ h+1 ∨ wt b u + 3*d ≤ 2*h+3 ∨ d = 0) : goal b u d h ps := by
  obtain ⟨t, budget, tree⟩ := consecutive (wt b u) d h cost
  apply replay tree budget bd
  rintro x ⟨_, sx, count, _⟩
  exact ⟨sx, count ▸ packMem b sx⟩

end HHW.Upper
