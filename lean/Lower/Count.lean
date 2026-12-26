import Lower.Base
namespace HHW.Lower

/-! Pascal's triangle.  Caching the first 32 rows only affects evaluation
    time; every theorem below holds without any bound on the universe. -/

private def row : Nat → List Nat
  | 0 => [1]
  | n + 1 =>
    let xs := row n
    List.zipWithAll (fun a b => a.getD 0 + b.getD 0) (0 :: xs) xs

private def cache : Array (Array Nat) :=
  ((List.range 32).map (fun n => (row n).toArray)).toArray

def binom (n k : Nat) : Nat :=
  let xs := if n < 32 then cache[n]?.getD #[] else (row n).toArray
  xs[k]?.getD 0

private theorem binom_eq (n k : Nat) : binom n k = (row n)[k]?.getD 0 := by
  by_cases h : n < 32
  · simp [binom, h, cache]
  · simp [binom, h]

@[simp] theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  induction n with
  | zero => rw [binom_eq]; rfl
  | succ n ih =>
    rw [binom_eq] at ih ⊢
    rw [row, List.getElem?_zipWithAll]
    simpa using ih

@[simp] theorem binom_zero_succ (k : Nat) : binom 0 (k + 1) = 0 := by
  simp [binom_eq, row]

theorem binom_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n (k + 1) + binom n k := by
  simp only [binom_eq, row, List.getElem?_zipWithAll, List.getElem?_cons_succ]
  cases (row n)[k]? <;> cases (row n)[k+1]? <;> simp [Nat.add_comm]

private def signedCount (U : List Nat) (d : Nat) : List (List Nat) → Int
  | [] => binom U.length d
  | p :: R => signedCount U d R - signedCount (U.filter (fun x => x ∉ p)) d R

/-- Inclusion-exclusion count of the d-subsets meeting every pool in R. -/
def count (U : List Nat) (d : Nat) (R : List (List Nat)) : Nat :=
  (signedCount U d R).toNat

private theorem signedCount_zero (U : List Nat) (R : List (List Nat)) :
    signedCount U 0 R = if R = [] then 1 else 0 := by
  induction R generalizing U with
  | nil => simp [signedCount]
  | cons p R ih => simp [signedCount, ih]

private theorem signedCount_nil_succ (d : Nat) (R : List (List Nat)) :
    signedCount [] (d + 1) R = 0 := by
  cases R <;> simp [signedCount]

private theorem signedCount_step (a : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) :
    signedCount (a :: U) (d + 1) R =
      signedCount U (d + 1) R + signedCount U d (R.filter (fun p => a ∉ p)) := by
  induction R generalizing U with
  | nil => simp [signedCount, binom_succ]
  | cons p R ih =>
    by_cases ha : a ∈ p
    · simp [signedCount, ha, ih]; omega
    · simp [signedCount, ha, ih]; omega

private theorem signedCount_nonneg (U : List Nat) (d : Nat) (R : List (List Nat)) :
    0 ≤ signedCount U d R := by
  induction U generalizing d R with
  | nil =>
    cases d with
    | zero => simp [signedCount_zero]; split <;> omega
    | succ d => simp [signedCount_nil_succ]
  | cons a U ih =>
    cases d with
    | zero => simp [signedCount_zero]; split <;> omega
    | succ d => rw [signedCount_step]; exact Int.add_nonneg (ih _ _) (ih _ _)

theorem count_split (U : List Nat) (d : Nat) (R : List (List Nat)) (q : List Nat) :
    count U d R = count (avoid U q) d R + count U d (q :: R) := by
  have hn := signedCount_nonneg (avoid U q) d R
  have hp := signedCount_nonneg U d (q :: R)
  unfold count
  rw [← Int.toNat_add hn hp, signedCount, avoid]
  congr 1; omega

@[simp] theorem count_zero (U : List Nat) (R : List (List Nat)) :
    count U 0 R = if R = [] then 1 else 0 := by
  unfold count
  rw [signedCount_zero]
  split <;> rfl

@[simp] theorem count_nil_succ (d : Nat) (R : List (List Nat)) :
    count [] (d + 1) R = 0 := by
  simp [count, signedCount_nil_succ]

theorem count_step (a : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) :
    count (a :: U) (d + 1) R =
      count U (d + 1) R + count U d (R.filter (fun p => a ∉ p)) := by
  unfold count
  rw [signedCount_step, Int.toNat_add (signedCount_nonneg ..) (signedCount_nonneg ..)]

variable {a d h : Nat} {U X : List Nat} {R : List (List Nat)}

private theorem valid_skip (a : Nat) (hx : Valid U d R X) : Valid (a :: U) d R X :=
  ⟨hx.1, List.subset_cons_of_subset a hx.2.1, hx.2.2⟩

private theorem valid_take (ha : a ∉ U) (hx : Valid U d (R.filter (fun p => a ∉ p)) X) :
    Valid (a :: U) (d + 1) R (a :: X) := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => ha (hx.2.1 h), hx.1⟩,
    List.cons_subset.mpr ⟨by simp, List.subset_cons_of_subset a hx.2.1⟩,
    by simp [hx.2.2.1], ?_⟩
  intro p hp
  by_cases hap : a ∈ p
  · exact ⟨a, by simp, hap⟩
  · obtain ⟨b, hb, hbp⟩ := hx.2.2.2 p (List.mem_filter.mpr ⟨hp, by simp [hap]⟩)
    exact ⟨b, by simp [hb], hbp⟩

theorem count_pos (hu : U.Nodup) (hc : 0 < count U d R) : ∃ X, Valid U d R X := by
  induction U generalizing d R with
  | nil =>
    cases d with
    | zero =>
      cases R with
      | nil => exact ⟨[], by simp [Valid]⟩
      | cons => simp at hc
    | succ => simp at hc
  | cons a U ih =>
    obtain ⟨ha, hu⟩ := List.nodup_cons.mp hu
    cases d with
    | zero =>
      cases R with
      | nil => exact ⟨[], by simp [Valid]⟩
      | cons => simp at hc
    | succ d =>
      rw [count_step] at hc
      by_cases hn : 0 < count U (d + 1) R
      · obtain ⟨X, hx⟩ := ih hu hn
        exact ⟨X, valid_skip a hx⟩
      · have hp : 0 < count U d (R.filter (fun p => a ∉ p)) := by omega
        obtain ⟨X, hx⟩ := ih hu hp
        exact ⟨a :: X, valid_take ha hx⟩

/-- An identifying leaf cannot contain two different sets. -/
theorem count_one (hu : U.Nodup)
    (one : ∀ X Y, Valid U d R X → Valid U d R Y → X.Perm Y) :
    count U d R ≤ 1 := by
  induction U generalizing d R with
  | nil =>
    cases d with
    | zero => rw [count_zero]; split <;> omega
    | succ => simp
  | cons a U ih =>
    obtain ⟨ha, hu⟩ := List.nodup_cons.mp hu
    cases d with
    | zero => rw [count_zero]; split <;> omega
    | succ d =>
      rw [count_step]
      have hn : count U (d + 1) R ≤ 1 :=
        ih hu (fun X Y hx hy => one X Y (valid_skip a hx) (valid_skip a hy))
      have hp : count U d (R.filter (fun p => a ∉ p)) ≤ 1 :=
        ih hu (fun X Y hx hy => (one _ _ (valid_take ha hx) (valid_take ha hy)).cons_inv)
      by_cases nz : 0 < count U (d + 1) R
      · by_cases pz : 0 < count U d (R.filter (fun p => a ∉ p))
        · obtain ⟨X, hx⟩ := count_pos hu nz
          obtain ⟨Y, hy⟩ := count_pos hu pz
          have perm := one X (a :: Y) (valid_skip a hx) (valid_take ha hy)
          exact False.elim (ha (hx.2.1 (perm.mem_iff.mpr (by simp))))
        · omega
      · omega

private theorem tree_capacity {P : List Nat → Prop} (t : Tree h P) (hu : U.Nodup)
    (covers : ∀ X, Valid U d R X → P X) : count U d R ≤ 2 ^ h := by
  induction t generalizing U d R with
  | leaf one =>
    have h₁ := count_one hu (fun X Y hx hy => one X Y (covers X hx) (covers Y hy))
    exact Nat.le_trans h₁ (Nat.two_pow_pos _)
  | @ask h P q _ _ ih₀ ih₁ =>
    have hn : count (avoid U q) d R ≤ 2 ^ h := by
      apply ih₀ (List.Pairwise.filter _ hu)
      intro X hx
      constructor
      · exact covers X ⟨hx.1, fun _ hm => (List.mem_filter.mp (hx.2.1 hm)).1, hx.2.2⟩
      · rintro ⟨a,ha,hq⟩
        exact of_decide_eq_true (List.mem_filter.mp (hx.2.1 ha)).2 hq
    have hp : count U d (q :: R) ≤ 2 ^ h := by
      apply ih₁ hu
      intro X hx
      exact ⟨covers X ⟨hx.1, hx.2.1, hx.2.2.1, fun p h => hx.2.2.2 p (by simp [h])⟩,
        hx.2.2.2 q (by simp)⟩
    rw [count_split U d R q, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add hn hp

/-- A depth-h decision tree has at most 2^h leaves. -/
theorem count_le (hu : U.Nodup) (t : Solve h U d R) : count U d R ≤ 2 ^ h :=
  tree_capacity t hu (fun _ hx => hx)

end HHW.Lower
