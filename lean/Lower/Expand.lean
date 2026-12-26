import Lower.Pair
import Lower.Rename
import Lower.Count

namespace HHW.Lower

/-- A lower-bound assertion on numbered items 0,...,n-1. -/
structure Claim where
  n : Nat
  d : Nat
  h : Nat
  pools : List (List Nat)
  deriving DecidableEq

def Claim.Hard (s : Claim) : Prop := ¬ Solve s.h (List.range s.n) s.d s.pools

theorem Claim.capacity {s : Claim}
    (hc : 2 ^ s.h < count (List.range s.n) s.d s.pools) : s.Hard :=
  fun t => Nat.not_le_of_lt hc (count_le List.nodup_range t)

/-- Reverse one compression. Code 0 appends a forced defective item.
    Code b+1 adds a fresh item paired with the unconstrained item b. -/
def expandOne (s : Claim) : Nat → Option Claim
  | 0 => some ⟨s.n+1, s.d+1, s.h, [s.n] :: s.pools⟩
  | b+1 =>
    if b < s.n ∧ ∀ p ∈ s.pools, b ∉ p then
      some ⟨s.n+1, s.d+1, s.h+1, [s.n,b] :: s.pools⟩
    else none

theorem expandOne_sound {s t : Claim} {k : Nat}
    (hs : s.Hard) (eq : expandOne s k = some t) : t.Hard := by
  have fresh : s.n ∉ List.range s.n := by simp
  have inc : List.range s.n ⊆ List.range (s.n+1) := fun _ hm =>
    List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hm))
  have top : s.n ∈ List.range (s.n+1) := by simp
  cases k with
  | zero =>
    simp only [expandOne, Option.some.injEq] at eq
    subst t
    intro sol
    exact hs (single_compress fresh
      (weakenSolve (List.cons_subset.mpr ⟨top, inc⟩)
        (fun p hp => ⟨p, hp, List.Subset.refl p⟩) sol))
  | succ b =>
    rw [expandOne] at eq
    split at eq
    · rename_i guard
      obtain ⟨lt, disj⟩ := guard
      cases eq
      intro sol
      have both : s.n :: b :: List.range s.n ⊆ List.range (s.n+1) :=
        List.cons_subset.mpr ⟨top, List.cons_subset.mpr ⟨inc (List.mem_range.mpr lt), inc⟩⟩
      have compressed := pair_compress (Nat.ne_of_gt lt) fresh disj
        (weakenSolve both (fun p hp => ⟨p, hp, List.Subset.refl p⟩) sol)
      exact hs (weakenSolve (List.subset_cons_of_subset b (List.Subset.refl _))
        (fun p hp => ⟨p, hp, List.Subset.refl p⟩) compressed)
    · contradiction

def expand (s : Claim) : List Nat → Option Claim
  | [] => some s
  | k :: ks => (expandOne s k).bind (fun s' => expand s' ks)

theorem expand_sound {s t : Claim} {ks : List Nat}
    (hs : s.Hard) (eq : expand s ks = some t) : t.Hard := by
  induction ks generalizing s with
  | nil => simp only [expand, Option.some.injEq] at eq; exact eq ▸ hs
  | cons k ks ih =>
    obtain ⟨u, hu, eq'⟩ := Option.bind_eq_some_iff.mp eq
    exact ih (expandOne_sound hs hu) eq'

end HHW.Lower
