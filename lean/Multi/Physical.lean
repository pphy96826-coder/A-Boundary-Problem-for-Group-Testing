import Multi.Uniform

/-!
Each price vector is realized by disjoint physical blocks. This gives
the universal criteria with quantifiers over physical testing trees.
-/

namespace HHW.Clique.Multi

open Lower

variable {d i : Nat} {U : List Nat} {B : Nat → Prop} {P : List Nat → Prop}
  {w : Nat → Nat}

private theorem cost_le_sum (iu : i ∈ U) : w i ≤ total w U := by
  induction U with
  | nil => contradiction
  | cons j U ih =>
    rw [total_cons]
    rcases List.mem_cons.mp iu with rfl | m
    · omega
    · have := ih m
      omega

/-- Place label i's block in the i-th interval of a common width. -/
theorem layout_exists (nd : U.Nodup) (w : Nat → Nat) : ∃ K, Layout U K w := by
  let b := total w U + 1
  let K := fun i => List.range' (i*b) (w i+1)
  have separate (i j a) (iu : i ∈ U) (ai : a ∈ K i) (aj : a ∈ K j) : j ≤ i := by
    have right := (List.mem_range'_1.mp ai).2
    have left := (List.mem_range'_1.mp aj).1
    have fit : w i+1 ≤ b := Nat.succ_le_succ (cost_le_sum iu)
    apply Nat.le_of_not_gt
    intro lt
    have le := Nat.mul_le_mul_right b lt
    rw [Nat.succ_mul] at le
    omega
  refine ⟨K,nd,fun _ _ => List.nodup_range',fun _ _ => List.length_range',?_⟩
  intro i iu j ju a ai aj
  exact Nat.le_antisymm (separate j i a ju aj ai) (separate i j a iu ai aj)

/-- The height identity stated directly on every physical family. -/
def PhysicalOn (U : List Nat) (B : Nat → Prop) (P : List Nat → Prop) : Prop :=
  ∀ w K, Layout U K w → (∀ i ∈ U, 0 < w i → B i) → ∀ N R, Outside U w N R →
    Ambiguous (Residual P N R) → ∀ h, Tree h (Expanded U K (Residual P N R)) ↔
      total w U ≤ h ∧ Tree (h-total w U) (Residual P N R)

/-- Restriction to blocks of size two at one or two labels. -/
def PhysicalPairs (U : List Nat) (B : Nat → Prop) (P : List Nat → Prop) : Prop :=
  ∀ x y, B x → B y → ∀ K, Layout U K (pairPrice x y) →
    ∀ N R, Outside U (pairPrice x y) N R → (∀ q ∈ R, q.length ≤ 2) →
      Ambiguous (Residual P N R) →
      ¬ Tree (total (pairPrice x y) U) (Expanded U K (Residual P N R))

theorem physical_iff (nd : U.Nodup) (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ U) :
    PhysicalOn U B P ↔ Third B P := by
  constructor
  · intro valid
    apply (universal_on_iff (fun X px => (inputs X px).2)).mp
    intro w supp N R out amb h
    obtain ⟨K,l⟩ := layout_exists nd w
    exact (expansion_iff l (fun X hx => inputs X hx.1)).symm.trans
      (valid w K l supp N R out amb h)
  · exact fun c _ _ l supp _ _ out amb h => c.expand l inputs supp out amb h

theorem physical_pairs_iff (nd : U.Nodup) (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ U) :
    PhysicalPairs U B P ↔ PhysicalOn U B P := by
  rw [physical_iff nd inputs,← universal_on_iff (fun X px => (inputs X px).2),
    ← test_pairs_iff (fun X px => (inputs X px).2)]
  constructor
  · intro test x y bx by' N R out small amb t
    obtain ⟨K,l⟩ := layout_exists nd (pairPrice x y)
    exact test x y bx by' K l N R out small amb
      ((expansion_iff l (fun X hx => inputs X hx.1)).mpr t)
  · intro test x y bx by' K l N R out small amb t
    exact test x y bx by' N R out small amb
      ((expansion_iff l (fun X hx => inputs X hx.1)).mp t)

theorem physical_full_iff (nd : U.Nodup) (pos : 1 ≤ d) (u : Uniform d P)
    (inv : Invariant P) (sub : ∀ X, P X → X ⊆ U) :
    PhysicalOn U (fun _ => True) P ↔ FullLayer d P :=
  (physical_iff nd (fun X px => ⟨(u X px).1,sub X px⟩)).trans
    ((universal_on_iff sub).symm.trans (universal_full_iff pos u inv sub))

#print axioms layout_exists
#print axioms physical_iff
#print axioms physical_pairs_iff
#print axioms physical_full_iff

end HHW.Clique.Multi
