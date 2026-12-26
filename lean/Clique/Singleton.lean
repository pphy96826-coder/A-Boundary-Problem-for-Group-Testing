import Clique.Criterion
import ParityGraph

/-!
On a seven-item uniform family, every ambiguous history involving only
outside singleton tests has exact clique cost, whereas two positive pair
tests expose failure. Lists below are canonical representatives of sets.
-/

namespace HHW.Clique.Singleton
open Lower

def U := List.range 7
def C := [0,7]
def A := [0,1,2,3]
def B := [0,4,5,6]
def F := [A,B,[1,2,4,5],[1,3,4,6]]
def P (X : List Nat) := X ∈ F

private theorem data : ∀ X ∈ F, X.Nodup ∧ X ⊆ U ∧ X.length = 4 ∧
    (∀ i ∈ C, i ∈ X → i = 0) ∧ (0 ∈ X → X = A ∨ X = B) := by decide +kernel

theorem size_four : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = 4 :=
  fun X px => ⟨(data X px).1, (data X px).2.1, (data X px).2.2.1⟩

private theorem clean : ∀ X, P X → Clean 0 C X :=
  fun X px => ⟨(data X px).1, (data X px).2.2.2.1⟩

private theorem distinguish : ∀ X ∈ F, ∀ Y ∈ F,
    (2 ∈ X ↔ 2 ∈ Y) → (0 ∈ X ↔ 0 ∈ Y) → X = Y := by decide +kernel

private theorem hit {i : Nat} {X : List Nat} : Touch [i] X ↔ i ∈ X := by
  constructor
  · rintro ⟨j, jx, m⟩
    exact List.mem_singleton.mp m ▸ jx
  · exact fun m => ⟨i, m, .head _⟩

private theorem plain (n : Nat) : Tree (n+2) P := by
  refine .ask [2] (.ask [0] (.leaf ?_) (.leaf ?_)) (.ask [0] (.leaf ?_) (.leaf ?_))
  all_goals
    rintro X Y ⟨⟨px, ax⟩, bx⟩ ⟨⟨py, ay⟩, by'⟩
    simp only [hit] at ax ay bx by'
    have eq : X = Y := distinguish X px Y py
      (by first | exact iff_of_true ax ay | exact iff_of_false ax ay)
      (by first | exact iff_of_true bx by' | exact iff_of_false bx by')
    exact eq ▸ List.Perm.refl _

private def orientations : List (List Nat × Nat) :=
  [(A,0),(B,0),([1,2,4,5],0),([1,2,4,5],7),([1,3,4,6],0),([1,3,4,6],7)]
private def witnesses := orientations.map (fun pair => expand C 0 pair.2 pair.1)

private theorem valid : ∀ pair ∈ orientations, pair.1 ∈ F ∧ pair.2 ∈ C := by decide +kernel
private theorem distinct : witnesses.Pairwise (fun X Y => ¬ X.Perm Y) := by decide +kernel

theorem original : Exact C 0 P := by
  intro h
  constructor
  · intro t
    have le : 6 ≤ 2^h := by
      apply ParityGraph.packing t witnesses distinct
      intro Y m
      obtain ⟨⟨X,c⟩, hi, rfl⟩ := List.mem_map.mp m
      obtain ⟨px, hc⟩ := valid (X,c) hi
      exact ⟨X, px, c, hc, realizes_expand (by decide) (clean X px)⟩
    have hi : 3 ≤ h := by
      cases h with
      | zero => contradiction
      | succ h =>
        cases h with
        | zero => contradiction
        | succ h =>
          cases h with
          | zero => contradiction
          | succ h => omega
    have len : C.length = 2 := rfl
    refine ⟨by omega, ?_⟩
    rw [show h - (C.length - 1) = h-3+2 by omega]
    exact plain _
  · rintro ⟨le, tr⟩
    have out := expanded_upper (by decide : C.Nodup) (by decide) clean tr
    rwa [Nat.sub_add_cancel le] at out

private theorem only {N : List Nat} {R : List (List Nat)} (ext : External U 0 N R)
    (small : ∀ q ∈ R, q.length ≤ 1)
    (ra : Residual P N R A) (rb : Residual P N R B) : N = [] ∧ R = [] := by
  constructor
  · cases N with
    | nil => rfl
    | cons i _ =>
      obtain ⟨iu, _⟩ := ext.1 i (.head _)
      have cover : ∀ i ∈ U, i ∈ A ∨ i ∈ B := by decide +kernel
      rcases cover i iu with m | m
      · exact False.elim (ra.2.1 ⟨i,m,.head _⟩)
      · exact False.elim (rb.2.1 ⟨i,m,.head _⟩)
  · cases R with
    | nil => rfl
    | cons q qs =>
      have len := small q (.head _)
      obtain ⟨i, ia, iq⟩ := ra.2.2 q (.head _)
      have pos := List.length_pos_of_mem iq
      obtain ⟨j, eq⟩ := List.length_eq_one_iff.mp (show q.length = 1 by omega)
      subst q
      have a : j ∈ A := List.mem_singleton.mp iq ▸ ia
      have b : j ∈ B := hit.mp (rb.2.2 [j] (.head _))
      have common : ∀ i ∈ A, i ∈ B → i = 0 := by decide +kernel
      exact False.elim ((ext.2 [j] (.head _) j (.head _)).2 (common j a b))

/-- Every ambiguous history of external singleton tests gives the exact extra cost. -/
theorem all_singletons (N : List Nat) (R : List (List Nat))
    (ext : External U 0 N R) (small : ∀ q ∈ R, q.length ≤ 1)
    (amb : Ambiguous (Residual P N R)) : Exact C 0 (Residual P N R) := by
  by_cases both : Residual P N R A ∧ Residual P N R B
  · obtain ⟨rfl, rfl⟩ := only ext small both.1 both.2
    have eq : Residual P [] [] = P := by funext X; simp [Residual, Touch]
    rw [eq]
    exact original
  · have e : Exchange 0 (Residual P N R) := by
      intro X Y rx ry ix iy ne
      rcases (data X rx.1).2.2.2.2 ix with rfl | rfl <;>
        rcases (data Y ry.1).2.2.2.2 iy with rfl | rfl
      · exact False.elim (ne (.refl _))
      · exact False.elim (both ⟨rx, ry⟩)
      · exact False.elim (both ⟨ry, rx⟩)
      · exact False.elim (ne (.refl _))
    exact e.exact (by decide) (by decide) (fun X rx => clean X rx.1) amb

def pairs := [[3,6],[2,5]]

/-- The two positive pairs leave only A and B, so label 0 must be defective. -/
theorem pair_failure : External U 0 [] pairs ∧
    Ambiguous (Residual P [] pairs) ∧ ¬ Exact C 0 (Residual P [] pairs) := by
  have ext : External U 0 [] pairs := by unfold External; decide +kernel
  have eq : ∀ X ∈ F, (∀ q ∈ pairs, ∃ i ∈ q, i ∈ X) ↔ X = A ∨ X = B := by decide +kernel
  have res : ∀ X, Residual P [] pairs X ↔ X = A ∨ X = B := by
    intro X
    constructor
    · intro rx
      apply (eq X rx.1).mp
      intro q hq
      obtain ⟨i, ix, iq⟩ := rx.2.2 q hq
      exact ⟨i, iq, ix⟩
    · intro m
      have px : P X := by rcases m with rfl | rfl <;> unfold P <;> decide
      refine ⟨px, by simp [Touch], ?_⟩
      intro q hq
      obtain ⟨i, iq, ix⟩ := (eq X px).mpr m q hq
      exact ⟨i, ix, iq⟩
  refine ⟨ext, ⟨A, B, (res _).mpr (.inl rfl), (res _).mpr (.inr rfl), by decide +kernel⟩, ?_⟩
  intro ex
  obtain ⟨X, rx, out⟩ := ex.good (by decide) (fun Y ry => clean Y ry.1)
    (fun Y ry => (data Y ry.1).2.1)
  rcases (res X).mp rx with rfl | rfl <;> exact out (by decide)

#print axioms all_singletons
#print axioms pair_failure

end HHW.Clique.Singleton
