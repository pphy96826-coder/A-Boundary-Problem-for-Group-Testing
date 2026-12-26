import Budget.Upper
import BoundaryRule

/-!
# From unrestricted trees to finite budget checks

In an arbitrary tree the last two tests on each path can be made singletons
or pairs. This yields a finite interval of budgets in which to look for a
violation of an unrestricted individual-testing claim at a given count.
-/

namespace HHW.Budget

open HHW.Lower (Touch)

variable {b c d n h k : Nat} {q : List Nat} {P : List Nat → Prop}

/-- On a leaf with a positive answer, a single witness suffices. -/
private theorem cover_leaf (one : ∀ X Y, P X → P Y → X.Perm Y)
    (hit : ∀ X, P X → Touch q X) :
    ∃ r, r ⊆ q ∧ r.length ≤ 1 ∧ ∀ X, P X → Touch r X := by
  by_cases ok : ∃ X, P X
  · obtain ⟨X, hx⟩ := ok
    obtain ⟨a, ax, aq⟩ := hit X hx
    refine ⟨[a], ?_, by simp, ?_⟩
    · intro i hi
      exact (List.mem_singleton.mp hi).symm ▸ aq
    · exact fun Y hy => ⟨a, (one X Y hx hy).subset ax, List.mem_cons_self⟩
  · exact ⟨[], by simp, by simp, fun X hx => False.elim (ok ⟨X,hx⟩)⟩

/-- A positive branch of height at most one needs at most two witnesses. -/
private theorem cover_two (t : Lower.Tree h P) (small : h ≤ 1)
    (hit : ∀ X, P X → Touch q X) :
    ∃ r, r ⊆ q ∧ r.length ≤ 2 ∧ ∀ X, P X → Touch r X := by
  cases t with
  | leaf one =>
    obtain ⟨r, sub, len, all⟩ := cover_leaf one hit
    exact ⟨r, sub, by omega, all⟩
  | @ask k P p no yes =>
    have hz : k = 0 := by omega
    subst k
    obtain ⟨r, rq, lr, hr⟩ := cover_leaf
      (fun _ _ hx hy => Lower.Pair.zero_unique no hx hy) (fun X hx => hit X hx.1)
    obtain ⟨s, sq, ls, hs⟩ := cover_leaf
      (fun _ _ hx hy => Lower.Pair.zero_unique yes hx hy) (fun X hx => hit X hx.1)
    refine ⟨r ++ s, ?_, by rw [List.length_append]; omega, ?_⟩
    · intro i hi
      exact (List.mem_append.mp hi).elim (fun hi => rq hi) (fun hi => sq hi)
    · intro X hx
      by_cases pos : Touch p X
      · obtain ⟨a, ax, as⟩ := hs X ⟨hx,pos⟩
        exact ⟨a, ax, List.mem_append_right _ as⟩
      · obtain ⟨a, ax, ar⟩ := hr X ⟨hx,pos⟩
        exact ⟨a, ax, List.mem_append_left _ ar⟩

/-- No large pool is needed in the last two levels of any testing tree. -/
theorem Tree.of_plain (t : Lower.Tree h P) : Tree (h-2) h P := by
  induction t with
  | leaf one => exact .leaf one
  | @ask h P q no yes ihno ihyes =>
    by_cases small : h ≤ 1
    · obtain ⟨r, sub, len, hit⟩ := cover_two yes small (fun _ hx => hx.2)
      refine Tree.ask r (by omega : h-2 ≤ h+1-2) (.inl len) ?_ ?_
      · exact ihno.mono (fun X hx => ⟨hx.1, fun pos => hx.2 (hit X ⟨hx.1,pos⟩)⟩)
      · apply ihyes.mono
        rintro X ⟨hx, a, ax, ar⟩
        exact ⟨hx, a, ax, sub ar⟩
    · exact .ask q (by omega) (.inr (by omega)) ihno ihyes

theorem of_plain (s : HHW.Solvable n d h) : Solvable (h-2) n d h :=
  Tree.of_plain (Lower.ofSolvable s)

/-- For an unrestricted boundary at k, the single budget k-3 suffices
to realize the same boundary. -/
theorem from_unrestricted (hd : 1 ≤ d) (t : HHW.Last k d) (enough : k ≤ b+3) : Last b k d := by
  have lt := t.1
  exact ⟨lt, fun s => t.2.1.2 _ (by omega) s.forget,
    (of_plain t.after.1).weaken (by omega)⟩

/-- A universal finite budget for the unrestricted boundary at d. -/
theorem unrestricted_iff (hd : 1 ≤ d) (enough : 3*d ≤ b+3) :
    HHW.Last k d ↔ Last b k d := by
  obtain ⟨m, t⟩ := HHW.exists_last d hd
  have le := t.bounds hd
  have fixed : Last b m d := from_unrestricted hd t (by omega)
  constructor
  · exact fun s => (t.unique s) ▸ fixed
  · exact fun s => (fixed.unique s) ▸ t

/-- A violation with offset c transfers to a test at defect count b+1,
where b=n-4, with no more than b large pools on any path. -/
theorem shifted_counterexample (hd : 1 ≤ d) (lt : d < n) (bound : n+c ≤ 3*d)
    (short : HHW.Solvable n d (n-2)) :
    let b := n-4
    let m := 3*(b+1)-c
    d ≤ b+1 ∧ b+4+c ≤ 3*d ∧ b+1 < m ∧ Solvable b m (b+1) (m-2) := by
  let b := n-4
  have s : Solvable b n d (n-2) := of_plain short
  have size := twice_bad lt (by omega) s
  have seed : Solvable b (n-1+1) d (n-1-1) := by
    rw [show n-1+1 = n by omega]
    exact s
  let r := b+1-d
  have up := propagate hd (by omega) seed r
  rw [show d+r = b+1 by omega] at up
  refine ⟨by omega, by omega, by omega, ?_⟩
  apply saving_final (n := n-1+3*r+1) (by omega) (by omega) (by omega)
  exact up.lift (by omega)

/-- Testing only b with b+4+c ≤ 3D suffices for all counts through D.
The antecedent b+1 < m omits trivial or empty layers for large c. -/
theorem finite_check (c D : Nat)
    (checks : ∀ b, b+4+c ≤ 3*D →
      let m := 3*(b+1)-c
      b+1 < m → ¬ Solvable b m (b+1) (m-2))
    (hd : 1 ≤ d) (le : d ≤ D) (lt : d < n) (bound : n+c ≤ 3*d) :
    HHW.IndividualOptimal n d := by
  apply (HHW.individual_iff (by omega)).mpr
  intro s
  obtain ⟨_, upper, live, t⟩ := shifted_counterexample hd lt bound s
  exact checks (n-4) (by omega) live t

/-- The unrestricted shifted assertion is equivalent to one instance per
large-test budget. -/
theorem offset_iff (c : Nat) :
    (∀ n d, 1 ≤ d → d < n → n+c ≤ 3*d → HHW.IndividualOptimal n d) ↔
    (∀ b, let m := 3*(b+1)-c
          b+1 < m → ¬ Solvable b m (b+1) (m-2)) := by
  constructor
  · intro all b
    dsimp only
    intro lt s
    exact (all _ _ (by omega) lt (by omega)).2 _ (by omega) s.forget
  · intro checks n d hd lt bound
    exact finite_check c d (fun b _ => checks b) hd (Nat.le_refl _) lt bound

/-- Equivalently all the budgeted boundary deficits at b+1 are at most c. -/
theorem offset_boundary_iff (c : Nat) :
    (∀ n d, 1 ≤ d → d < n → n+c ≤ 3*d → HHW.IndividualOptimal n d) ↔
    (∀ b k, Last b k (b+1) → 3*(b+1) ≤ k+c) := by
  rw [offset_iff]
  constructor
  · intro checks b k t
    have lt := t.1
    by_cases live : b+1 < 3*(b+1)-c
    · have := (t.iff live).mp (checks b live)
      omega
    · omega
  · intro all b
    dsimp only
    intro live
    obtain ⟨k, t⟩ := exists_last b (b+1) (by omega)
    have := all b k t
    exact (t.iff live).mpr (by omega)

/-- The open strict one-third assertion in terms of one finite test for
each budget. -/
theorem strict_iff :
    (∀ n d, 1 ≤ d → d < n → n < 3*d → HHW.IndividualOptimal n d) ↔
    (∀ b, ¬ Solvable b (3*b+2) (b+1) (3*b)) := by
  change (∀ n d, 1 ≤ d → d < n → n+1 ≤ 3*d → HHW.IndividualOptimal n d) ↔ _
  rw [offset_iff]
  constructor
  · intro checks b
    have h := checks b (by omega)
    rwa [show 3*(b+1)-1 = 3*b+2 by omega, Nat.add_sub_cancel] at h
  · intro all b
    dsimp only
    rw [show 3*(b+1)-1 = 3*b+2 by omega, Nat.add_sub_cancel]
    exact fun _ => all b

end HHW.Budget
