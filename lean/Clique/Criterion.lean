import Clique.Exact

/-!
Characterization of exact compression after all external test histories.
One aggregate negative pool and positive tests on at most two labels
already suffice to witness failure. No common cardinality is required.
-/

namespace HHW.Clique

open Lower

variable {x : Nat} {C U X Y Z N : List Nat} {P : List Nat → Prop}
  {R : List (List Nat)}

/-- All tests are on the compressed ground set away from x. -/
def External (U : List Nat) (x : Nat) (N : List Nat) (R : List (List Nat)) : Prop :=
  (∀ i ∈ N, i ∈ U ∧ i ≠ x) ∧ ∀ q ∈ R, ∀ i ∈ q, i ∈ U ∧ i ≠ x

/-- Every ambiguous family left by such a transcript has exact clique cost. -/
def Universal (U C : List Nat) (x : Nat) (P : List Nat → Prop) : Prop :=
  ∀ N R, External U x N R → Ambiguous (Residual P N R) → Exact C x (Residual P N R)

/-- The restricted version only permits positive tests of size at most two.
    The aggregate negative pool is equivalent to singleton negatives. -/
def UniversalPairs (U C : List Nat) (x : Nat) (P : List Nat → Prop) : Prop :=
  ∀ N R, External U x N R → (∀ q ∈ R, q.length ≤ 2) →
    Ambiguous (Residual P N R) → Exact C x (Residual P N R)

private theorem clean_of_subset (fresh : Clean x C U) (nd : X.Nodup)
    (s : X ⊆ U) : Clean x C X :=
  ⟨nd, fun i ic ix => fresh.2 i ic (s ix)⟩

theorem Exchange.universal (e : Exchange x P) (nd : C.Nodup) (pos : 1 ≤ C.length)
    (fresh : Clean x C U) (sub : ∀ X, P X → X.Nodup ∧ X ⊆ U) :
    Universal U C x P := by
  intro N R ext amb
  have out : ∀ q ∈ R, x ∉ q := fun q hq m => (ext.2 q hq x m).2 rfl
  apply (e.residual out).exact nd pos _ amb
  intro X hx
  exact clean_of_subset fresh (sub X hx.1).1 (sub X hx.1).2

theorem Universal.pairs (u : Universal U C x P) : UniversalPairs U C x P :=
  fun N R ext _ => u N R ext

/-- The transcript shared by X and Y that excludes every alternative
    not lying between the two sets. -/
private def neg (U X Y : List Nat) : List Nat :=
  U.filter (fun i => decide (i ∉ X ++ Y))

private def cross (x : Nat) (X Y : List Nat) : List (List Nat) :=
  (X.erase x).flatMap (fun i => (Y.erase x).map (fun j => [i, j]))

private theorem mem_cross {q : List Nat} :
    q ∈ cross x X Y ↔ ∃ i ∈ X.erase x, ∃ j ∈ Y.erase x, [i, j] = q := by
  simp [cross]

private theorem external_cross (nx : X.Nodup) (ny : Y.Nodup) (sx : X ⊆ U) (sy : Y ⊆ U)
    (ix : x ∈ X) : External U x (neg U X Y) (cross x X Y) := by
  constructor
  · intro i hi
    obtain ⟨iu, outside⟩ := List.mem_filter.mp hi
    refine ⟨iu, ?_⟩
    intro e
    exact (of_decide_eq_true outside) (List.mem_append.mpr (.inl (e.symm ▸ ix)))
  · intro q hq a ha
    obtain ⟨i, ie, j, je, rfl⟩ := mem_cross.mp hq
    obtain ⟨ine, im⟩ := nx.mem_erase_iff.mp ie
    obtain ⟨jne, jm⟩ := ny.mem_erase_iff.mp je
    rcases List.mem_cons.mp ha with rfl | am
    · exact ⟨sx im, ine⟩
    · rw [List.mem_singleton.mp am]
      exact ⟨sy jm, jne⟩

private theorem small_cross (x : Nat) (X Y : List Nat) :
    ∀ q ∈ cross x X Y, q.length ≤ 2 := by
  intro q hq
  obtain ⟨_, _, _, _, rfl⟩ := mem_cross.mp hq
  exact Nat.le_refl _

private theorem survives (pz : P Z) (b : Between x X Y Z) :
    Residual P (neg U X Y) (cross x X Y) Z := by
  refine ⟨pz, ?_, ?_⟩
  · rintro ⟨i, iz, ineg⟩
    exact (of_decide_eq_true (List.mem_filter.mp ineg).2) (b.1 iz)
  · intro q hq
    obtain ⟨i, ie, j, je, rfl⟩ := mem_cross.mp hq
    rcases b.2 with left | right
    · exact ⟨i, left ie, .head _⟩
    · exact ⟨j, right je, .tail _ (.head _)⟩

private theorem between_of_survives (sz : Z ⊆ U)
    (rz : Residual P (neg U X Y) (cross x X Y) Z) : Between x X Y Z := by
  constructor
  · intro i iz
    by_cases inside : i ∈ X ++ Y
    · exact inside
    · exact False.elim (rz.2.1 ⟨i, iz, List.mem_filter.mpr ⟨sz iz, decide_eq_true inside⟩⟩)
  · by_cases left : X.erase x ⊆ Z
    · exact .inl left
    · obtain ⟨i, im, out⟩ : ∃ i ∈ X.erase x, i ∉ Z := by
        apply Classical.byContradiction
        intro bad
        apply left
        intro i im
        exact Classical.byContradiction (fun iz => bad ⟨i, im, iz⟩)
      right
      intro j jm
      obtain ⟨a, az, aq⟩ := rz.2.2 [i,j] (mem_cross.mpr ⟨i, im, j, jm, rfl⟩)
      rcases List.mem_cons.mp aq with rfl | am
      · exact False.elim (out az)
      · exact List.mem_singleton.mp am ▸ az

/-- Necessity. The two given inputs survive the pair transcript. Exact
    addition of a nonzero cost forces a good realization of x, and that
    realization witnesses the exchange property. -/
theorem UniversalPairs.exchange (u : UniversalPairs U C x P) (many : 2 ≤ C.length)
    (fresh : Clean x C U) (sub : ∀ X, P X → X.Nodup ∧ X ⊆ U) : Exchange x P := by
  intro X Y px py ix _ ne
  obtain ⟨nx, sx⟩ := sub X px
  obtain ⟨ny, sy⟩ := sub Y py
  have amb : Ambiguous (Residual P (neg U X Y) (cross x X Y)) := by
    refine ⟨X, Y, survives px ⟨?_, .inl List.erase_subset⟩,
      survives py ⟨?_, .inr List.erase_subset⟩, ne⟩
    · exact fun _ m => List.mem_append.mpr (.inl m)
    · exact fun _ m => List.mem_append.mpr (.inr m)
  have ex := u _ _ (external_cross nx ny sx sy ix) (small_cross x X Y) amb
  obtain ⟨Z, rz, out⟩ := ex.good many
    (fun W hw => clean_of_subset fresh (sub W hw.1).1 (sub W hw.1).2)
    (fun W hw => (sub W hw.1).2)
  exact ⟨Z, rz.1, out, between_of_survives (sub Z rz.1).2 rz⟩

/-- The exchange condition is equivalent to exact compression under every
    external history that leaves at least two candidates. -/
theorem universal_iff (nd : C.Nodup) (many : 2 ≤ C.length)
    (fresh : Clean x C U) (sub : ∀ X, P X → X.Nodup ∧ X ⊆ U) :
    Universal U C x P ↔ Exchange x P :=
  ⟨fun u => u.pairs.exchange many fresh sub, fun e => e.universal nd (by omega) fresh sub⟩

/-- Positive pairs and singletons suffice to test the entire criterion. -/
theorem universal_pairs_iff (nd : C.Nodup) (many : 2 ≤ C.length)
    (fresh : Clean x C U) (sub : ∀ X, P X → X.Nodup ∧ X ⊆ U) :
    UniversalPairs U C x P ↔ Universal U C x P :=
  ⟨fun u => (universal_iff nd many fresh sub).mpr (u.exchange many fresh sub),
    Universal.pairs⟩

#print axioms universal_iff
#print axioms universal_pairs_iff

end HHW.Clique
