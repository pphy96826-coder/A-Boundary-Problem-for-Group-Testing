import Clique.Base

namespace HHW.Clique

open Lower

variable {x c i h : Nat} {C X Y Z q : List Nat} {P Q : List Nat → Prop}

/-- Every distinct pair in C is positive. Equivalently, at most one
    member of C is good. -/
def OneGood (C Y : List Nat) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → i ∈ Y ∨ j ∈ Y

/-- Project an expanded input after the other clique labels were found
    defective. The compressed label x inherits the status of c. -/
def project (C : List Nat) (x c : Nat) (Y : List Nat) : List Nat :=
  (if c ∈ Y then [x] else []) ++ Y.filter (fun i => decide (i ∉ C ∧ i ≠ x))

theorem mem_project :
    i ∈ project C x c Y ↔ (c ∈ Y ∧ i = x) ∨ (i ∈ Y ∧ i ∉ C ∧ i ≠ x) := by
  by_cases cy : c ∈ Y <;> simp [project, cy]

theorem clean_project (C : List Nat) (x c : Nat) (ny : Y.Nodup) :
    Clean x C (project C x c Y) := by
  constructor
  · unfold project
    refine List.nodup_append.mpr ⟨?_, List.Pairwise.filter _ ny, ?_⟩
    · split <;> simp
    intro i hi j hj
    have ne := (of_decide_eq_true (List.mem_filter.mp hj).2).2
    have ix : i = x := by
      split at hi
      · exact List.mem_singleton.mp hi
      · contradiction
    exact ix.symm ▸ ne.symm
  · intro i ic ix
    rcases mem_project.mp ix with ⟨_, e⟩ | ⟨_, out, _⟩
    · exact e
    · exact False.elim (out ic)

theorem realizes_project (ny : Y.Nodup) (xy : x ∈ Y → x ∈ C)
    (rest : ∀ i ∈ C, i ≠ c → i ∈ Y) : Realizes C x c (project C x c Y) Y := by
  refine ⟨ny, ?_⟩
  intro i
  constructor
  · intro iy
    by_cases ic : i ∈ C
    · refine .inr ⟨ic, ?_⟩
      by_cases e : i = c
      · exact .inr (mem_project.mpr (.inl ⟨e ▸ iy, rfl⟩))
      · exact .inl e
    · have ix : i ≠ x := fun e => ic (e.symm ▸ xy (e ▸ iy))
      exact .inl ⟨mem_project.mpr (.inr ⟨iy, ic, ix⟩), ix⟩
  · rintro (⟨ip, ne⟩ | ⟨ic, ine | xp⟩)
    · exact (mem_project.mp ip).elim (fun t => False.elim (ne t.2)) (fun t => t.1)
    · exact rest i ic ine
    · rcases mem_project.mp xp with ⟨cy, _⟩ | ⟨_, _, ne⟩
      · by_cases e : i = c
        · exact e.symm ▸ cy
        · exact rest i ic e
      · exact False.elim (ne rfl)

theorem project_queries (C : List Nat) (x c : Nat) (q : List Nat) :
    ∃ p, ∀ Y, Touch q (project C x c Y) ↔ Touch p Y := by
  refine ⟨(if x ∈ q then [c] else []) ++ q.filter (fun i => decide (i ∉ C ∧ i ≠ x)), ?_⟩
  intro Y
  constructor
  · rintro ⟨i, im, iq⟩
    rcases mem_project.mp im with ⟨cy, rfl⟩ | ⟨iy, cond⟩
    · exact ⟨c, cy, List.mem_append.mpr (.inl (by simp [iq]))⟩
    · exact ⟨i, iy, List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨iq, decide_eq_true cond⟩))⟩
  · rintro ⟨i, iy, im⟩
    rcases List.mem_append.mp im with hm | hm
    · split at hm
      · rename_i xq
        exact ⟨x, mem_project.mpr (.inl ⟨List.mem_singleton.mp hm ▸ iy, rfl⟩), xq⟩
      · contradiction
    · obtain ⟨iq, cond⟩ := List.mem_filter.mp hm
      exact ⟨i, mem_project.mpr (.inr ⟨iy, of_decide_eq_true cond⟩), iq⟩

/-- Prepend singleton tests. The continuation may depend on their outcomes. -/
theorem scan (A : List Nat)
    (cont : ∀ R : List Nat → Prop, (∀ Y, R Y → Q Y) →
      (∀ Y Z, R Y → R Z → ∀ i ∈ A, i ∈ Y ↔ i ∈ Z) → Tree h R) :
    Tree (h + A.length) Q := by
  induction A generalizing Q with
  | nil => exact cont Q (fun _ hq => hq) (by simp)
  | cons a A ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    refine .ask [a] (ih ?_) (ih ?_)
    · intro R sub agree
      apply cont R (fun Y ry => (sub Y ry).1)
      intro Y Z ry rz i hi
      rcases List.mem_cons.mp hi with rfl | m
      · exact iff_of_false (fun iy => (sub Y ry).2 ⟨i, iy, .head _⟩)
          (fun iz => (sub Z rz).2 ⟨i, iz, .head _⟩)
      · exact agree Y Z ry rz i m
    · intro R sub agree
      apply cont R (fun Y ry => (sub Y ry).1)
      intro Y Z ry rz i hi
      rcases List.mem_cons.mp hi with rfl | m
      · have found : ∀ W, R W → i ∈ W := by
          intro W rw'
          obtain ⟨j, jw, jq⟩ := (sub W rw').2
          exact List.mem_singleton.mp jq ▸ jw
        exact iff_of_true (found Y ry) (found Z rz)
      · exact agree Y Z ry rz i m

/-- Test all members of C except a. If a tested member is good, use it
    as the representative. Otherwise use a. Then run the compressed tree. -/
theorem expand_tree (t : Tree h P) (nd : C.Nodup) (pos : 1 ≤ C.length)
    (ok : ∀ Y, Q Y → Y.Nodup ∧ (x ∈ Y → x ∈ C) ∧ OneGood C Y)
    (legal : ∀ Y, Q Y → ∀ c ∈ C, (∀ i ∈ C, i ≠ c → i ∈ Y) → P (project C x c Y)) :
    Tree (h + (C.length - 1)) Q := by
  obtain ⟨a, ac⟩ : ∃ a, a ∈ C := by
    cases C with
    | nil => simp at pos
    | cons a _ => exact ⟨a, .head _⟩
  rw [← List.length_erase_of_mem ac]
  apply scan
  intro R sub agree
  obtain ⟨c, hc, rest⟩ : ∃ c ∈ C, ∀ Y, R Y → ∀ i ∈ C, i ≠ c → i ∈ Y := by
    by_cases all : ∀ Y, R Y → ∀ i ∈ C.erase a, i ∈ Y
    · exact ⟨a, ac, fun Y ry i hi ne => all Y ry i (nd.mem_erase_iff.mpr ⟨ne, hi⟩)⟩
    · simp only [Classical.not_forall] at all
      obtain ⟨Y, ry, c, cm, cy⟩ := all
      have hc := List.erase_subset cm
      refine ⟨c, hc, ?_⟩
      intro Z rz i hi ne
      exact ((ok Z (sub Z rz)).2.2 i hi c hc ne).resolve_right
        (fun cz => cy ((agree Y Z ry rz c cm).mpr cz))
  have r : ∀ Y, R Y → Realizes C x c (project C x c Y) Y := by
    intro Y ry
    obtain ⟨ny, xy, _⟩ := ok Y (sub Y ry)
    exact realizes_project ny xy (rest Y ry)
  refine transfer (project C x c) t (fun Y ry => legal Y (sub Y ry) c hc (rest Y ry)) ?_ ?_
  · intro Y Z ry rz e
    refine (List.perm_ext_iff_of_nodup (r Y ry).1 (r Z rz).1).mpr ?_
    intro i
    rw [(r Y ry).2, (r Z rz).2, e.mem_iff (a := i), e.mem_iff (a := x)]
  · intro q
    obtain ⟨p, hp⟩ := project_queries C x c q
    exact ⟨p, fun Y _ => hp Y⟩

#print axioms expand_tree

end HHW.Clique
