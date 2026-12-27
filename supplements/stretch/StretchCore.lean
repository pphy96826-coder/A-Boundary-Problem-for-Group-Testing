import Budget.WidthShift
import Lower.Rename

/-!
# Disjoint positive triples

Use the first 3k labels for the marked triples. No other item is constrained.
-/

namespace HHW.Stretch
open Budget.WidthSparse

def groups : Nat → Nat → Blocks
  | _, 0 => []
  | a, k+1 => ⟨a,a+1,a+2⟩ :: groups (a+3) k

def pools (R : Blocks) : List (List Nat) :=
  R.map fun t => [t.a,t.b,t.c]

/-- The decision problem with k disjoint triples given positive for free. -/
def Marked (n d k h : Nat) : Prop :=
  Lower.Solve h (List.range n) d (pools (groups 0 k))

/-- A matching upper bound and exclusion of every smaller height. -/
def MarkedExact (n d k h : Nat) : Prop :=
  Marked n d k h ∧ ∀ j < h, ¬ Marked n d k j

variable {a n m d k h r : Nat}

private theorem groups_length : (groups a k).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [groups, ih]

private theorem groups_deck : deck (groups a k) = List.range' a (3*k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [groups, deck, ih, Nat.mul_succ]
    rfl

private theorem hits_of_pools {R : Blocks} {X : List Nat}
    (valid : ∀ p ∈ pools R, Lower.Touch p X) : hits R X := by
  induction R with
  | nil => trivial
  | cons t R ih =>
    refine ⟨three.mp (valid _ (List.mem_cons_self ..)), ih ?_⟩
    intro p hp
    exact valid p (List.mem_cons_of_mem _ hp)

theorem marked_upper_canonical (hd : 8 ≤ d) (small : k < d) (size : n ≤ 3*d+2+3*r) :
    Marked n d k (3*d+r-1-k) := by
  let R := groups 0 k
  let U := List.range' (3*k) (3*d+2+3*r-3*k)
  have len : R.length = k := groups_length
  have eq : deck R ++ U = List.range (3*d+2+3*r) := by
    rw [show deck R = List.range (3*k) from groups_deck.trans List.range_eq_range'.symm,
      show U = (List.range (3*d+2+3*r-3*k)).map (3*k + ·) from List.range'_eq_map_range,
      ← List.range_add, Nat.add_sub_of_le (by omega)]
  have nd : (deck R ++ U).Nodup := eq.symm ▸ List.nodup_range
  have upper := Budget.WidthShift.front (by decide : 4 ≤ 4) (by decide : 1 ≤ 2)
    (by decide : 1 ≤ 1) (.inr (by decide)) Budget.WidthShift.row_four hd nd
    (r := r) (by simp only [U, List.length_range', len]; omega)
    (by omega) (.inl (by omega)) (h := 3*d+r-1-k)
    (b := d+2+r-k) (v := d+1-k) (by omega) (by omega) (by omega)
  apply Lower.Tree.mono upper.toCapped.forget.forget
  rintro X ⟨nx, sub, length, hit⟩
  refine ⟨⟨nx, length, hits_of_pools hit, trivial⟩, ?_⟩
  rw [List.nil_append, eq]
  exact sub.trans (List.range_subset.mpr size)

theorem shrink_marked (le : m ≤ n) (sol : Marked n d k h) : Marked m d k h :=
  Lower.weakenSolve (List.range_subset.mpr le)
    (fun q hq => ⟨q,hq,List.Subset.refl _⟩) sol

private theorem raise_height {P : List Nat → Prop} (t : Lower.Tree h P)
    (le : h ≤ m) : Lower.Tree m P := by
  induction t generalizing m with
  | leaf one => exact .leaf one
  | ask q _ _ no yes =>
    cases m with
    | zero => omega
    | succ m => exact .ask q (no (by omega)) (yes (by omega))

theorem marked_block (hd : 8 ≤ d) (small : k < d)
    (lower : ¬ Marked (3*d+3*r) d k (3*d+r-2-k))
    (lo : 3*d+3*r ≤ n) (hi : n ≤ 3*d+3*r+2) :
    MarkedExact n d k (3*d+r-1-k) := by
  refine ⟨marked_upper_canonical hd small (by omega), ?_⟩
  intro j hj t
  exact lower (raise_height (shrink_marked lo t) (by omega))

#print axioms marked_block
end HHW.Stretch
