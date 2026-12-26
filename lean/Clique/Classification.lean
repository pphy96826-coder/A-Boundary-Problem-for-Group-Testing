import Clique.Support

/-!
Universal clique compression at every label characterizes disjoint unions
of complete uniform layers. The classes are intrinsic to the input family.
-/

namespace HHW.Clique

variable {a b c d x : Nat} {U X Y : List Nat} {P : List Nat → Prop}

/-- Two labels occur together in at least one candidate. -/
def Together (P : List Nat → Prop) (a b : Nat) : Prop :=
  ∃ X, P X ∧ a ∈ X ∧ b ∈ X

theorem Together.symm (ab : Together P a b) : Together P b a := by
  obtain ⟨X, px, ax, bx⟩ := ab
  exact ⟨X, px, bx, ax⟩

/-- On the support, co-occurrence is an equivalence relation. Every
    candidate is a d-subset of one class and all such subsets occur. -/
def DisjointLayers (d : Nat) (P : List Nat → Prop) : Prop :=
  (∀ a b c, Together P a b → Together P b c → Together P a c) ∧
  ∀ X, P X ↔ X.Nodup ∧ X.length = d ∧ ∃ a, ∀ j ∈ X, Together P a j

theorem Together.trans (u : Uniform d P) (inv : Invariant P)
    (e : ∀ x, Exchange x P) (ab : Together P a b) (bc : Together P b c) :
    Together P a c := by
  obtain ⟨X, px, ax, bx⟩ := ab
  obtain ⟨Y, py, by', cy⟩ := bc
  by_cases same : a = b
  · exact ⟨Y, py, same.symm ▸ by', cy⟩
  have av := (intersecting_available u inv e px py bx by' c).mpr (.inl cy)
  rcases av with cx | all
  · exact ⟨X, px, ax, cx⟩
  · exact ⟨c :: X.erase b, all b bx, .tail _ ((List.mem_erase_of_ne same).mpr ax), .head _⟩

private theorem has_member (len : X.length = d) (pos : 1 ≤ d) : ∃ i, i ∈ X := by
  cases X with
  | nil => simp at len; omega
  | cons i _ => exact ⟨i, .head _⟩

/-- Full classification of uniform families satisfying exchange at every
    label. The positive cardinality assumption avoids an empty support
    for the singleton family consisting of the empty set. -/
theorem all_exchange_iff (pos : 1 ≤ d) (u : Uniform d P) (inv : Invariant P) :
    (∀ x, Exchange x P) ↔ DisjointLayers d P := by
  constructor
  · intro e
    refine ⟨fun _ _ _ => Together.trans u inv e, ?_⟩
    intro X
    constructor
    · intro px
      obtain ⟨nx, lx⟩ := u X px
      obtain ⟨a, ax⟩ := has_member lx pos
      exact ⟨nx, lx, a, fun j jx => ⟨X, px, ax, jx⟩⟩
    · rintro ⟨nx, lx, a, all⟩
      obtain ⟨i, ix⟩ := has_member lx pos
      obtain ⟨Y, py, ay, _⟩ := all i ix
      apply fill_available u inv e py nx lx
      intro j jx
      obtain ⟨Z, pz, az, jz⟩ := all j jx
      exact (intersecting_available u inv e py pz ay az j).mpr (.inl jz)
  · intro layers x X Y px py ix iy ne
    obtain ⟨nx, lx⟩ := u X px
    obtain ⟨ny, ly⟩ := u Y py
    obtain ⟨j, jy, jx⟩ := outside_of_ne ny nx (ly.trans lx.symm) (fun p => ne p.symm)
    obtain ⟨nz, lz⟩ := replaced u px ix jx
    refine ⟨j :: X.erase x, (layers.2 _).mpr ⟨nz, lz, x, ?_⟩, ?_, ?_, .inl
      (List.subset_cons_self _ _)⟩
    · intro i im
      rcases List.mem_cons.mp im with rfl | m
      · exact ⟨Y, py, iy, jy⟩
      · exact ⟨X, px, ix, List.erase_subset m⟩
    · intro m
      rcases List.mem_cons.mp m with eq | xm
      · exact jx (eq ▸ ix)
      · exact nx.not_mem_erase xm
    · intro i im
      rcases List.mem_cons.mp im with rfl | m
      · exact List.mem_append.mpr (.inr jy)
      · exact List.mem_append.mpr (.inl (List.erase_subset m))

/-- Choose any clique of at least two members for each label of the ground
    set, disjoint from the other original labels. After every outside
    history leaving at least two candidates, all these expansions add
    precisely the clique cost if and only if the original family is a
    disjoint union of complete d-layers. -/
theorem all_labels_iff {K : Nat → List Nat} (pos : 1 ≤ d) (u : Uniform d P)
    (inv : Invariant P) (sub : ∀ X, P X → X ⊆ U)
    (cliques : ∀ x ∈ U, (K x).Nodup ∧ 2 ≤ (K x).length ∧ Clean x (K x) U) :
    (∀ x ∈ U, Universal U (K x) x P) ↔ DisjointLayers d P := by
  have inside : ∀ x ∈ U, Universal U (K x) x P ↔ Exchange x P := by
    intro x hx
    obtain ⟨nd, many, clean⟩ := cliques x hx
    exact universal_iff nd many clean (fun X px => ⟨(u X px).1, sub X px⟩)
  rw [← all_exchange_iff pos u inv]
  constructor
  · intro good x X Y px py ix iy ne
    have xu := sub X px ix
    exact ((inside x xu).mp (good x xu)) X Y px py ix iy ne
  · exact fun e x hx => (inside x hx).mpr (e x)

#print axioms all_exchange_iff
#print axioms all_labels_iff

end HHW.Clique
