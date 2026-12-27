import Budget.WidthSparseCore

/-!
# An obstruction to all-positive openings

A Hall condition stated by counting pools contained in any set of labels
is sufficient to choose disjoint triples. Hence an exclusion for given
positive triples also excludes every opening with that Hall property.
-/
namespace HHW.Stretch.Opening

open Classical
open Budget.WidthSparse
open Lower (Valid Tree Touch)

abbrev SetOfLabels := Nat → Prop
abbrev Pools := List (List Nat)

noncomputable def count {α : Type} (p : α → Prop) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + count p xs

def inside (q : List Nat) (B : SetOfLabels) : Prop := ∀ x ∈ q, B x
noncomputable def demand (Q : Pools) (B : SetOfLabels) : Nat :=
  count (fun q => inside q B) Q
noncomputable def supply (U : List Nat) (A B : SetOfLabels) : Nat :=
  count (fun x => B x ∧ ¬ A x) U

def empty : SetOfLabels := fun _ => False
def union (B C : SetOfLabels) : SetOfLabels := fun x => B x ∨ C x
def inter (B C : SetOfLabels) : SetOfLabels := fun x => B x ∧ C x
def block (A : SetOfLabels) (x : Nat) : SetOfLabels := fun y => A y ∨ y = x

def Hall (U : List Nat) (Q : Pools) (A : SetOfLabels) : Prop :=
  ∀ B, demand Q B ≤ supply U A B
def Tight (U : List Nat) (Q : Pools) (A B : SetOfLabels) : Prop :=
  demand Q B = supply U A B

variable {U V q : List Nat} {Q : Pools} {A B C : SetOfLabels} {x : Nat}

private theorem demand_cons (q : List Nat) (Q : Pools) (B : SetOfLabels) :
    demand (q :: Q) B = (if inside q B then 1 else 0) + demand Q B := by
  simp only [demand, count]

private theorem supermodular (Q : Pools) (B C : SetOfLabels) :
    demand Q B + demand Q C ≤ demand Q (inter B C) + demand Q (union B C) := by
  induction Q with
  | nil => simp [demand, count]
  | cons q Q ih =>
    simp only [demand_cons]
    have h₁ : inside q B → inside q (union B C) :=
      fun h y hy => Or.inl (h y hy)
    have h₂ : inside q C → inside q (union B C) :=
      fun h y hy => Or.inr (h y hy)
    have h₃ : inside q B → inside q C → inside q (inter B C) :=
      fun h g y hy => ⟨h y hy, g y hy⟩
    split <;> split <;> split <;> split <;> first | omega | solve_by_elim

private theorem modular (U : List Nat) (A B C : SetOfLabels) :
    supply U A B + supply U A C = supply U A (inter B C) + supply U A (union B C) := by
  induction U with
  | nil => simp [supply, count]
  | cons x U ih =>
    unfold supply at *
    by_cases h : A x <;> by_cases b : B x <;> by_cases c : C x <;>
      simp only [count, show inter B C x = (B x ∧ C x) from rfl,
        show union B C x = (B x ∨ C x) from rfl, h, b, c] <;> simp_all <;> omega

private theorem tight_union (h : Hall U Q A)
    (b : Tight U Q A B) (c : Tight U Q A C) : Tight U Q A (union B C) := by
  unfold Tight at *
  have := supermodular Q B C
  have := modular U A B C
  have := h (inter B C)
  have := h (union B C)
  omega

private theorem supply_empty (U : List Nat) (A : SetOfLabels) :
    supply U A empty = 0 := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    unfold supply at *
    simp [count, empty] at ih ⊢
    exact ih

private theorem covered (h : Hall U Q A)
    (bad : ∀ y ∈ q, ∃ B, Tight U Q A B ∧ B y) :
    ∃ B, Tight U Q A B ∧ inside q B := by
  induction q with
  | nil =>
    have e := h empty
    rw [supply_empty] at e
    exact ⟨empty, by unfold Tight; rw [supply_empty]; omega, by simp [inside]⟩
  | cons x q ih =>
    obtain ⟨B, b, bx⟩ := bad x (.head _)
    obtain ⟨C, c, cv⟩ := ih fun y hy => bad y (.tail _ hy)
    refine ⟨union B C, tight_union h b c, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl bx
    · exact Or.inr (cv _ hy)

private theorem supply_zero (U : List Nat)
    (miss : ∀ y ∈ U, B y → A y) : supply U A B = 0 := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    have no : ¬ (B x ∧ ¬ A x) := fun t => t.2 (miss x (.head _) t.1)
    have e := ih (fun y hy => miss y (.tail _ hy))
    unfold supply at e ⊢
    simp [count, no, e]

private theorem supply_unchanged (away : ∀ y ∈ U, B y → y ≠ x) :
    supply U (block A x) B = supply U A B := by
  unfold supply
  induction U with
  | nil => rfl
  | cons y U ih =>
    have e : (B y ∧ ¬ block A x y) = (B y ∧ ¬ A y) := by
      have a := away y (.head _)
      unfold block
      apply propext
      grind
    simp only [count, e, ih fun z hz => away z (.tail _ hz)]
    split <;> rfl

private theorem supply_drop (nd : U.Nodup) :
    supply U A B ≤ supply U (block A x) B + 1 := by
  induction U with
  | nil => simp [supply, count]
  | cons y U ih =>
    obtain ⟨out, tail⟩ := List.nodup_cons.mp nd
    by_cases e : y = x
    · subst y
      have t : supply U (block A x) B = supply U A B :=
        supply_unchanged (fun z hz _ eq => out (eq ▸ hz))
      unfold supply at t ⊢
      simp only [count, t]
      split <;> omega
    · have h := ih tail
      unfold supply at h ⊢
      simp only [count, block, e, or_false] at h ⊢
      split <;> omega

private theorem choose (nd : U.Nodup) (h : Hall U (q :: Q) A) :
    ∃ x ∈ q, x ∈ U ∧ ¬ A x ∧ Hall U Q (block A x) := by
  have tail : Hall U Q A := by
    intro B
    have g := h B
    rw [demand_cons] at g
    omega
  have existsFree : ∃ x ∈ q, ∀ B, Tight U Q A B → ¬ B x := by
    apply Classical.byContradiction
    intro fail
    have bad : ∀ y ∈ q, ∃ B, Tight U Q A B ∧ B y := by
      intro y hy
      apply Classical.byContradiction
      intro none
      exact fail ⟨y, hy, fun B b byx => none ⟨B, b, byx⟩⟩
    obtain ⟨B, b, sub⟩ := covered tail bad
    have a := h B
    rw [demand_cons, if_pos sub] at a
    unfold Tight at b
    omega
  obtain ⟨x, hx, free⟩ := existsFree
  have ok : x ∈ U ∧ ¬ A x := by
    apply Classical.byContradiction
    intro bad
    let B : SetOfLabels := fun y => y = x
    have z : supply U A B = 0 := by
      apply supply_zero
      intro y hy e
      change y = x at e
      subst y
      exact Classical.byContradiction (fun no => bad ⟨hy, no⟩)
    have g := tail B
    exact free B (by unfold Tight; omega) rfl
  refine ⟨x, hx, ok.1, ok.2, ?_⟩
  intro B
  have g := tail B
  by_cases bx : B x
  · have strict : demand Q B ≠ supply U A B := fun eq => free B eq bx
    have drop := supply_drop (A := A) (B := B) (x := x) nd
    omega
  · rw [supply_unchanged (x := x) (fun y _ byy e => bx (e ▸ byy))]
    exact g

def fits : Pools → List Nat → Prop
  | [], [] => True
  | q :: Q, x :: V => x ∈ q ∧ fits Q V
  | _, _ => False

theorem distinct_representatives (nd : U.Nodup) (h : Hall U Q A) :
    ∃ V, V.Nodup ∧ (∀ y ∈ V, y ∈ U ∧ ¬ A y) ∧ fits Q V := by
  induction Q generalizing A with
  | nil => exact ⟨[], by simp, by simp, trivial⟩
  | cons q Q ih =>
    obtain ⟨x, hx, xu, xa, next⟩ := choose nd h
    obtain ⟨V, nv, sub, f⟩ := ih next
    have out : x ∉ V := fun xv => (sub x xv).2 (.inr rfl)
    refine ⟨x :: V, List.nodup_cons.mpr ⟨out, nv⟩, ?_, hx, f⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨xu,xa⟩
    · exact ⟨(sub y hy).1, fun ay => (sub y hy).2 (.inl ay)⟩


def copies : Pools → Pools
  | [] => []
  | q :: Q => q :: q :: q :: copies Q

private theorem demand_copies (Q : Pools) (B : SetOfLabels) :
    demand (copies Q) B = 3 * demand Q B := by
  induction Q with
  | nil => simp [copies, demand, count]
  | cons q Q ih =>
    simp only [copies, demand_cons, ih]
    omega

private theorem unpack (fit : fits (copies Q) V) :
    ∃ R : Blocks, R.length = Q.length ∧ deck R = V ∧
      ∀ X, hits R X → ∀ p ∈ Q, Touch p X := by
  induction Q generalizing V with
  | nil =>
    cases V with
    | nil => exact ⟨[],rfl,rfl, by simp⟩
    | cons => contradiction
  | cons q Q ih =>
    match V with
    | [] | [_] | [_,_] => simp [copies, fits] at fit
    | a :: b :: c :: V =>
      simp only [copies, fits] at fit
      obtain ⟨ha,hb,hc,rest⟩ := fit
      obtain ⟨R,len,eq,h⟩ := ih rest
      refine ⟨⟨a,b,c⟩ :: R, by simp [len], by simp [deck,eq], ?_⟩
      intro X hit p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases hit.1 with h | h | h
        · exact ⟨a,h,ha⟩
        · exact ⟨b,h,hb⟩
        · exact ⟨c,h,hc⟩
      · exact h X hit.2 p hp

/-- Test containment is counted with multiplicity. The condition says that
    every set of labels can accommodate three representatives of each pool
    lying entirely inside it. -/
theorem triple_representatives (nd : U.Nodup)
    (h : ∀ B, 3 * demand Q B ≤ supply U empty B) :
    ∃ R : Blocks, R.length = Q.length ∧ (deck R).Nodup ∧ deck R ⊆ U ∧
      ∀ X, hits R X → ∀ p ∈ Q, Touch p X := by
  have hall : Hall U (copies Q) empty := fun B => by rw [demand_copies]; exact h B
  obtain ⟨V,nv,sub,f⟩ := distinct_representatives nd hall
  obtain ⟨R,len,eq,hit⟩ := unpack f
  subst V
  exact ⟨R,len,nv,fun _ hx => (sub _ hx).1,hit⟩

/-- If the continuation at the all-positive history Q fits height h but
    the same height cannot solve Q.length disjoint positive triples, some
    label set contains strictly more pools than one per three labels. -/
theorem obstruction {d h : Nat} (nd : U.Nodup)
    (lower : ∀ R : Blocks, R.length = Q.length → (deck R).Nodup → deck R ⊆ U →
      ¬ Tree h (fun X => X.Nodup ∧ X ⊆ U ∧ X.length = d ∧ hits R X))
    (cont : Tree h (Valid U d Q)) :
    ∃ B, supply U empty B < 3 * demand Q B := by
  apply Classical.byContradiction
  intro no
  have h₁ : ∀ B, 3 * demand Q B ≤ supply U empty B :=
    fun B => Nat.le_of_not_gt (fun lt => no ⟨B,lt⟩)
  obtain ⟨R,len,ok,sub,hit⟩ := triple_representatives nd h₁
  apply lower R len ok sub
  apply cont.mono
  rintro X ⟨nx,sx,lx,hx⟩
  exact ⟨nx,sx,lx,hit X hx⟩

end HHW.Stretch.Opening

#print axioms HHW.Stretch.Opening.distinct_representatives
#print axioms HHW.Stretch.Opening.triple_representatives
#print axioms HHW.Stretch.Opening.obstruction
