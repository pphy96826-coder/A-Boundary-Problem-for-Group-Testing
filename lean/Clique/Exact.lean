import Clique.Compression

/-!
General compression for an arbitrary family satisfying the exchange rule.
Candidates need not have a common size. Only nontrivial restricted families
are used in the history-independent criterion.
-/

namespace HHW.Clique

open Lower

variable {x c i h : Nat} {C U X Y Z q : List Nat} {P Q : List Nat → Prop}

/-- All realizations of the compressed inputs at the given clique. -/
def Expanded (C : List Nat) (x : Nat) (P : List Nat → Prop) (Y : List Nat) : Prop :=
  ∃ X, P X ∧ ∃ c ∈ C, Realizes C x c X Y

/-- At least two distinct sets remain. -/
def Ambiguous (P : List Nat → Prop) : Prop :=
  ∃ X Y, P X ∧ P Y ∧ ¬ X.Perm Y

/-- Exact addition of the clique cost, including budgets below the cost. -/
def Exact (C : List Nat) (x : Nat) (P : List Nat → Prop) : Prop :=
  ∀ h, Tree h (Expanded C x P) ↔ C.length - 1 ≤ h ∧ Tree (h - (C.length - 1)) P

/-- We do not require the predicate defining a family to contain every
    ordering of an input. -/
private def Reordered (P : List Nat → Prop) (X : List Nat) : Prop :=
  ∃ Y, P Y ∧ X.Perm Y

private theorem reordered_tree (t : Tree h P) : Tree h (Reordered P) := by
  induction t with
  | leaf one =>
    apply Tree.leaf
    rintro X Y ⟨A, pa, xa⟩ ⟨B, pb, yb⟩
    exact xa.trans ((one _ _ pa pb).trans yb.symm)
  | ask q _ _ no yes =>
    refine .ask q (no.mono ?_) (yes.mono ?_)
    · rintro X ⟨⟨Y, py, e⟩, miss⟩
      refine ⟨Y, ⟨py, ?_⟩, e⟩
      rintro ⟨i, iy, iq⟩
      exact miss ⟨i, e.mem_iff.mpr iy, iq⟩
    · rintro X ⟨⟨Y, py, e⟩, i, ix, iq⟩
      exact ⟨Y, ⟨py, i, e.mem_iff.mp ix, iq⟩, e⟩

theorem Realizes.oneGood (r : Realizes C x c X Y) : OneGood C Y := by
  intro i ic j jc ne
  by_cases e : i = c
  · exact .inr ((r.2 j).mpr (.inr ⟨jc, .inl (e ▸ ne.symm)⟩))
  · exact .inl ((r.2 i).mpr (.inr ⟨ic, .inl e⟩))

theorem Realizes.free (r : Realizes C x c X Y) (xy : x ∈ Y) : x ∈ C := by
  rcases (r.2 x).mp xy with ⟨_, ne⟩ | ⟨xc, _⟩
  · exact False.elim (ne rfl)
  · exact xc

/-- After all but i have been certified defective, projecting with i
    recovers the compressed input regardless of its original orientation. -/
theorem Realizes.recover (r : Realizes C x c X Y) (clean : Clean x C X)
    (hc : c ∈ C) (hi : i ∈ C) (rest : ∀ j ∈ C, j ≠ i → j ∈ Y) :
    (project C x i Y).Perm X := by
  refine (List.perm_ext_iff_of_nodup (clean_project C x i r.1).1 clean.1).mpr ?_
  intro j
  rw [mem_project]
  constructor
  · rintro (⟨iy, rfl⟩ | ⟨jy, jc, _⟩)
    · apply (r.status clean hc).mp
      by_cases e : c = i
      · exact e.symm ▸ iy
      · exact rest c hc e
    · exact ((r.2 j).mp jy).elim (fun t => t.1) (fun t => False.elim (jc t.1))
  · intro jx
    by_cases e : j = x
    · exact .inl ⟨(r.2 i).mpr (.inr ⟨hi, .inr (e ▸ jx)⟩), e⟩
    · exact .inr ⟨(r.2 j).mpr (.inl ⟨jx, e⟩), fun jc => e (clean.2 j jc jx), e⟩

theorem expanded_upper (nd : C.Nodup) (pos : 1 ≤ C.length)
    (clean : ∀ X, P X → Clean x C X) (t : Tree h P) :
    Tree (h + (C.length - 1)) (Expanded C x P) := by
  refine expand_tree (x := x) (reordered_tree t) nd pos ?_ ?_
  · rintro Y ⟨X, px, c, _, r⟩
    exact ⟨r.1, r.free, r.oneGood⟩
  · rintro Y ⟨X, px, c, hc, r⟩ i hi rest
    exact ⟨X, px, r.recover (clean X px) hc hi rest⟩

/-- If the compressed label must be defective, the entire clique is
    predetermined and its expansion costs no further tests. -/
theorem expanded_free (pos : 1 ≤ C.length) (clean : ∀ X, P X → Clean x C X)
    (all : ∀ X, P X → x ∈ X) (t : Tree h P) : Tree h (Expanded C x P) := by
  obtain ⟨i, hi⟩ : ∃ i, i ∈ C := by
    cases C with
    | nil => simp at pos
    | cons i _ => exact ⟨i, .head _⟩
  have rest : ∀ Y, Expanded C x P Y → ∀ j ∈ C, j ≠ i → j ∈ Y := by
    rintro Y ⟨X, px, c, _, r⟩ j jc _
    exact (r.2 j).mpr (.inr ⟨jc, .inr (all X px)⟩)
  have model : ∀ Y, Expanded C x P Y → Realizes C x i (project C x i Y) Y := by
    intro Y hy
    have R := rest Y hy
    obtain ⟨X, _, c, _, r⟩ := hy
    exact realizes_project r.1 r.free R
  refine transfer (project C x i) (reordered_tree t) ?_ ?_ ?_
  · intro Y hy
    have R := rest Y hy
    obtain ⟨X, px, c, hc, r⟩ := hy
    exact ⟨X, px, r.recover (clean X px) hc hi R⟩
  · intro Y Z hy hz e
    refine (List.perm_ext_iff_of_nodup (model Y hy).1 (model Z hz).1).mpr ?_
    intro j
    rw [(model Y hy).2, (model Z hz).2, e.mem_iff (a := j), e.mem_iff (a := x)]
  · intro q
    obtain ⟨p, hp⟩ := project_queries C x i q
    exact ⟨p, fun Y _ => hp Y⟩

theorem Exchange.exact (e : Exchange x P) (nd : C.Nodup) (pos : 1 ≤ C.length)
    (clean : ∀ X, P X → Clean x C X) (amb : Ambiguous P) : Exact C x P := by
  intro h
  constructor
  · intro t
    obtain ⟨tr, le⟩ := compress_exchange t nd pos clean e
      (fun X px c hc Y r => ⟨X, px, c, hc, r⟩)
    refine ⟨?_, tr⟩
    obtain ⟨X, Y, px, py, ne⟩ := amb
    by_cases ix : x ∈ X
    · by_cases iy : x ∈ Y
      · obtain ⟨Z, pz, out, _⟩ := e X Y px py ix iy ne
        exact le Z pz out
      · exact le Y py iy
    · exact le X px ix
  · rintro ⟨le, t⟩
    have tr := expanded_upper nd pos clean t
    rwa [Nat.sub_add_cancel le] at tr

/-- Conversely, exact addition of a nonzero clique cost requires a
    feasible input in which x is good. Repeated subtraction would
    otherwise reduce a finite tree below that cost. -/
theorem Exact.good (e : Exact C x P) (many : 2 ≤ C.length)
    (clean : ∀ X, P X → Clean x C X) (sub : ∀ X, P X → X ⊆ U) :
    ∃ X, P X ∧ x ∉ X := by
  apply Classical.byContradiction
  intro bad
  have all : ∀ X, P X → x ∈ X := by
    intro X px
    exact Classical.byContradiction (fun out => bad ⟨X, px, out⟩)
  have finite : Tree (0 + U.length) P := by
    apply scan
    intro R incl eq
    apply Tree.leaf
    intro X Y rx ry
    have px := incl X rx
    have py := incl Y ry
    refine (List.perm_ext_iff_of_nodup (clean X px).1 (clean Y py).1).mpr ?_
    exact fun i => ⟨fun ix => (eq X Y rx ry i (sub X px ix)).mp ix,
      fun iy => (eq X Y rx ry i (sub Y py iy)).mpr iy⟩
  have impossible : ∀ n, Tree n P → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t
      obtain ⟨le, tr⟩ := (e n).mp (expanded_free (by omega) clean all t)
      exact ih _ (by omega) tr
  exact impossible _ finite

#print axioms Exchange.exact
#print axioms Exact.good

end HHW.Clique
