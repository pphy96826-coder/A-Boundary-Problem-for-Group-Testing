import Model

namespace HHW

/- Reuse a strategy on a new family. The encoding f must be injective on this
   family, and g turns each old pool into a pool with the same answer. -/
private theorem reindexTree {P R : Nat → Prop} {h t : Nat}
    (old : Can h P) (bound : h ≤ t) (f g : Nat → Nat)
    (incl : ∀ x, R x → P (f x))
    (inj : ∀ x y, R x → R y → f x = f y → x = y)
    (resp : ∀ q x, hit (g q) x = hit q (f x)) : Can t R := by
  induction old generalizing R t with
  | leaf one =>
    exact .leaf fun x y hx hy => inj x y hx hy (one _ _ (incl x hx) (incl y hy))
  | ask q _ _ ih₀ ih₁ =>
    cases t with
    | zero => omega
    | succ t =>
      apply Can.ask (g q)
      · exact ih₀ (Nat.le_of_succ_le_succ bound)
          (fun x hx => ⟨incl x hx.1, (resp q x).symm.trans hx.2⟩)
          (fun x y hx hy => inj x y hx.1 hy.1)
      · exact ih₁ (Nat.le_of_succ_le_succ bound)
          (fun x hx => ⟨incl x hx.1, (resp q x).symm.trans hx.2⟩)
          (fun x y hx hy => inj x y hx.1 hy.1)

private theorem restrictTree {P R : Nat → Prop} {h t : Nat}
    (old : Can h P) (bound : h ≤ t) (incl : ∀ x, R x → P x) : Can t R :=
  reindexTree old bound id id incl (fun _ _ _ _ e => e) (fun _ _ => rfl)

private theorem liftBound {n n' d h t : Nat}
    (old : Solvable n d h) (size : n = n') (bound : h ≤ t) : Solvable n' d t := by
  subst n'
  exact restrictTree old bound (fun _ hx => hx)

private theorem hitShift (q x : Nat) : hit (2*q) x = hit q (x/2) := by
  have high := Nat.and_div_two (a := 2*q) (b := x)
  have low := Nat.and_mod_two_eq_one (a := 2*q) (b := x)
  rw [show 2*q/2 = q by omega] at high
  apply Bool.eq_iff_iff.mpr
  simp only [hit, bne_iff_ne]
  omega

private def fixedBit (b : Nat) (P : Nat → Prop) (x : Nat) :=
  x % 2 = b ∧ P (x/2)

private theorem addBit {P : Nat → Prop} {h : Nat}
    (b : Nat) (old : Can h P) : Can h (fixedBit b P) := by
  apply reindexTree old (Nat.le_refl _) (fun x => x/2) (fun q => 2*q)
    (fun _ hx => hx.2) _ hitShift
  intro x y hx hy e
  have := hx.1
  have := hy.1
  omega

private theorem dropGood {n d h : Nat} (old : Solvable (n+1) d h) :
    Solvable n d h := by
  apply reindexTree old (Nat.le_refl _) (fun x => 2*x) (fun q => q/2)
  · intro x hx
    cases d with
    | zero => cases n <;> simp_all [masks]
    | succ d =>
      rw [masks]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro x y _ _ e
    omega
  · intro q x
    have comm (a b : Nat) : hit a b = hit b a := by unfold hit; rw [Nat.and_comm]
    rw [comm, ← hitShift, comm]

private theorem bitCases {x n d : Nat} (hx : x ∈ masks (n+1) (d+1)) :
    fixedBit 0 (fun y => y ∈ masks n (d+1)) x ∨
    fixedBit 1 (fun y => y ∈ masks n d) x := by
  rw [masks, List.mem_append] at hx
  rcases hx with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    left
    exact ⟨by omega, (show 2*y/2 = y by omega).symm ▸ hy⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    right
    exact ⟨by omega, (show (2*y+1)/2 = y by omega).symm ▸ hy⟩

private theorem hitOne (x : Nat) : hit 1 x = (x % 2 != 0) := by
  simp [hit]

private theorem hitPair (x : Nat) : hit 3 x = (x % 4 != 0) := by
  unfold hit
  rw [Nat.and_comm]
  change (x &&& (2^2 - 1) != 0) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem noneBad (n t : Nat) : Solvable n 0 t := by
  apply Can.leaf
  intro x y hx hy
  cases n <;> simp [masks] at hx hy <;> exact hx.trans hy.symm

/-- Individual testing, leaving the last bit to the known count. -/
theorem individual (n d : Nat) : Solvable n d (n-1) := by
  induction n generalizing d with
  | zero =>
    apply Can.leaf
    intro x y hx hy
    cases d <;> simp [masks] at hx hy
    exact hx.trans hy.symm
  | succ n ih =>
    cases d with
    | zero => exact noneBad _ _
    | succ d =>
      cases n with
      | zero =>
        apply Can.leaf
        intro x y hx hy
        cases d <;> simp [masks] at hx hy
        exact hx.trans hy.symm
      | succ n =>
        apply Can.ask 1
        · apply restrictTree (addBit 0 (ih (d+1))) (Nat.le_refl _)
          rintro x ⟨hx, h⟩
          simp only [hitOne, bne_eq_false_iff_eq] at h
          exact (bitCases hx).resolve_right (fun e => by have := e.1; omega)
        · apply restrictTree (addBit 1 (ih d)) (Nat.le_refl _)
          rintro x ⟨hx, h⟩
          simp only [hitOne, bne_iff_ne] at h
          exact (bitCases hx).resolve_left (fun e => h e.1)

/-- Ask the low pair. On a positive answer, ask the first bit to locate
    one bad item. The other item need not be good. -/
theorem pair_step {n d t u : Nat} (neg : Solvable n (d+1) t)
    (pos : Solvable (n+1) d u) :
    Solvable (n+2) (d+1) (max (t+1) (u+2)) := by
  rw [show max (t+1) (u+2) = max t (u+1) + 1 by omega]
  apply Can.ask 3
  · apply restrictTree (addBit 0 (addBit 0 neg)) (Nat.le_max_left _ _)
    rintro x ⟨hx, h⟩
    simp only [hitPair, bne_eq_false_iff_eq] at h
    have a := (bitCases hx).resolve_right (fun e => by have := e.1; omega)
    exact ⟨a.1, (bitCases a.2).resolve_right (fun e => by have := e.1; omega)⟩
  · apply restrictTree (h := u+1) _ (Nat.le_max_right _ _) (fun _ hx => hx)
    apply Can.ask 1
    · apply restrictTree (addBit 0 (addBit 1 (dropGood pos))) (Nat.le_refl _)
      rintro x ⟨⟨hx, h⟩, h'⟩
      simp only [hitPair, bne_iff_ne] at h
      simp only [hitOne, bne_eq_false_iff_eq] at h'
      have a := (bitCases hx).resolve_right (fun e => by have := e.1; omega)
      exact ⟨a.1, (bitCases a.2).resolve_left (fun e => by have := e.1; omega)⟩
    · apply restrictTree (addBit 1 pos) (Nat.le_refl _)
      rintro x ⟨⟨hx, _⟩, h'⟩
      simp only [hitOne, bne_iff_ne] at h'
      exact (bitCases hx).resolve_left (fun e => h' e.1)

/-- Only the last seed is needed for the finite counterexample. -/
theorem upper27_of_seed8 (seed8 : Solvable 26 8 23) : Solvable 27 9 25 :=
  pair_step (n := 25) (d := 8) (individual 25 9) seed8

/-- Eight finite strategies suffice for the whole two-parameter family. -/
theorem propagate
    (seeds : ∀ d, 1 ≤ d → d ≤ 8 → Solvable (18+d) d (7+2*d))
    (k d : Nat) (hk : 9 ≤ k) : Solvable (2*k+d) d (k+2*d-2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m generalizing d with
  | zero =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact noneBad _ _
    by_cases hs : d ≤ 8
    · exact liftBound (seeds d hd hs) rfl (by omega)
    by_cases h9 : d = 9
    · subst d
      exact upper27_of_seed8 (seeds 8 (by decide) (by decide))
    exact liftBound (individual _ _) rfl (by omega)
  | succ m ih =>
    induction d with
    | zero => exact noneBad _ _
    | succ d hd =>
      have hneg := ih (d+1)
      have hpos : Solvable (2*(9+m)+(d+1)+1) d (9+(m+1)+2*d-2) :=
        liftBound hd (by omega) (by omega)
      exact liftBound (pair_step hneg hpos) (by omega) (by omega)

/-- In particular, at density one third we save a test for every d ≥ 9. -/
theorem diagonal
    (seeds : ∀ d, 1 ≤ d → d ≤ 8 → Solvable (18+d) d (7+2*d))
    (d : Nat) (hd : 9 ≤ d) : Solvable (3*d) d (3*d-2) :=
  liftBound (propagate seeds d d hd) (by omega) (by omega)

/-- The rounded bound also holds when the number of good items is odd. -/
theorem off_diagonal
    (seeds : ∀ d, 1 ≤ d → d ≤ 8 → Solvable (18+d) d (7+2*d))
    (n d : Nat) (h : 17 ≤ n-d) :
    Solvable n d (min (n-1) ((n-d+1)/2+2*d-2)) := by
  rw [Nat.min_def]
  split
  · exact individual n d
  · let k := (n-d+1)/2
    have full := propagate seeds k d (by omega)
    have sizes : 2*k+d = n ∨ 2*k+d = n+1 := by omega
    rcases sizes with he | ho
    · exact liftBound full he (Nat.le_refl _)
    · exact dropGood (liftBound full ho (Nat.le_refl _))

end HHW
