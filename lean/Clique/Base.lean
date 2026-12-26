import Lower.Pair

/-!
Compression of an isolated clique of known positive pairs.
The compressed label x is defective precisely when every clique member is
defective. If x is good, any one member of the clique may be the good one.
The label x may either belong to the clique or be a fresh name.
-/

namespace HHW.Clique

open Lower

variable {x c a h : Nat} {C X Y Z q : List Nat} {P Q : List Nat → Prop}

/-- All compressed inputs omit each original clique label other than x. -/
def Clean (x : Nat) (C : List Nat) (X : List Nat) : Prop :=
  X.Nodup ∧ ∀ i ∈ C, i ∈ X → i = x

/-- The realization with c carrying the status of x. -/
def Realizes (C : List Nat) (x c : Nat) (X Y : List Nat) : Prop :=
  Y.Nodup ∧ ∀ i, i ∈ Y ↔ (i ∈ X ∧ i ≠ x) ∨ (i ∈ C ∧ (i ≠ c ∨ x ∈ X))

/-- All realizations are legal candidates in Q. -/
def Lifts (C : List Nat) (x : Nat) (P Q : List Nat → Prop) : Prop :=
  ∀ X, P X → ∀ c ∈ C, ∀ Y, Realizes C x c X Y → Q Y

def expand (C : List Nat) (x c : Nat) (X : List Nat) : List Nat :=
  X.erase x ++ if x ∈ X then C else C.erase c

theorem realizes_expand (nd : C.Nodup) (clean : Clean x C X) :
    Realizes C x c X (expand C x c X) := by
  have dis : ∀ i ∈ X.erase x, ∀ j ∈ C, i ≠ j := by
    intro i hi j hj e
    obtain ⟨ne, hx⟩ := clean.1.mem_erase_iff.mp hi
    exact ne (clean.2 i (e.symm ▸ hj) hx)
  refine ⟨?_, ?_⟩
  · unfold expand
    split
    · exact List.nodup_append.mpr ⟨clean.1.erase _, nd, dis⟩
    · exact List.nodup_append.mpr ⟨clean.1.erase _, nd.erase _,
        fun i hi j hj => dis i hi j (List.erase_subset hj)⟩
  · intro i
    by_cases hx : x ∈ X <;>
      simp [expand, hx, clean.1.mem_erase_iff, nd.mem_erase_iff, and_comm]

theorem Realizes.length (r : Realizes C x c X Y) (nd : C.Nodup)
    (clean : Clean x C X) (hc : c ∈ C) :
    Y.length = X.length + (C.length - 1) := by
  have r' := realizes_expand (c := c) nd clean
  have perm := (List.perm_ext_iff_of_nodup r.1 r'.1).mpr
    (fun i => (r.2 i).trans (r'.2 i).symm)
  rw [perm.length_eq, expand, List.length_append]
  by_cases hx : x ∈ X
  · rw [if_pos hx, List.length_erase_of_mem hx]
    have : 0 < X.length := List.length_pos_of_mem hx
    have : 0 < C.length := List.length_pos_of_mem hc
    omega
  · rw [if_neg hx, List.erase_of_not_mem hx, List.length_erase_of_mem hc]

theorem Realizes.status (r : Realizes C x c X Y) (clean : Clean x C X) (hc : c ∈ C) :
    c ∈ Y ↔ x ∈ X := by
  rw [r.2]
  constructor
  · rintro (⟨cx, ne⟩ | ⟨_, ne | hx⟩)
    · exact False.elim (ne (clean.2 c hc cx))
    · exact False.elim (ne rfl)
    · exact hx
  · exact fun hx => .inr ⟨hc, .inr hx⟩

theorem Realizes.outside (r : Realizes C x c X Y) (away : ¬ Touch q C) :
    Touch q Y ↔ Touch (q.filter (· != x)) X := by
  constructor
  · rintro ⟨i, iy, iq⟩
    rcases (r.2 i).mp iy with ⟨ix, ne⟩ | ⟨ic, _⟩
    · exact ⟨i, ix, List.mem_filter.mpr ⟨iq, bne_iff_ne.mpr ne⟩⟩
    · exact False.elim (away ⟨i, ic, iq⟩)
  · rintro ⟨i, ix, iq⟩
    obtain ⟨mem, ne⟩ := List.mem_filter.mp iq
    exact ⟨i, (r.2 i).mpr (.inl ⟨ix, bne_iff_ne.mp ne⟩), mem⟩

theorem Realizes.restore (nd : C.Nodup) (ha : a ∈ C) (clean : Clean x C X)
    (hc : c ∈ C.erase a) (r : Realizes (C.erase a) x c X Y) :
    Realizes C x c X (a :: Y) := by
  have ne := (nd.mem_erase_iff.mp hc).1.symm
  refine ⟨List.nodup_cons.mpr ⟨?_, r.1⟩, ?_⟩
  · intro ay
    rcases (r.2 a).mp ay with ⟨ax, hne⟩ | ⟨am, _⟩
    · exact hne (clean.2 a ha ax)
    · exact nd.not_mem_erase am
  · intro i
    by_cases e : i = a
    · subst i
      exact iff_of_true (.head _) (.inr ⟨ha, .inl ne⟩)
    · simp [r.2, nd.mem_erase_iff, e]

/-- Transfer a tree along an embedding that pulls tests back to tests.
    The test relation need only hold on feasible inputs. -/
theorem transfer (f : List Nat → List Nat) (t : Tree h Q)
    (map : ∀ X, P X → Q (f X))
    (inj : ∀ X Y, P X → P Y → (f X).Perm (f Y) → X.Perm Y)
    (pull : ∀ q, ∃ p, ∀ X, P X → (Touch q (f X) ↔ Touch p X)) : Tree h P := by
  induction t generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => inj _ _ hx hy (one _ _ (map X hx) (map Y hy)))
  | ask q _ _ no yes =>
    obtain ⟨p, rel⟩ := pull q
    refine .ask p (no ?_ ?_ ?_) (yes ?_ ?_ ?_)
    · exact fun X hx => ⟨map X hx.1, mt (rel X hx.1).mp hx.2⟩
    · exact fun X Y hx hy => inj X Y hx.1 hy.1
    · intro q'
      obtain ⟨p', e⟩ := pull q'
      exact ⟨p', fun X hx => e X hx.1⟩
    · exact fun X hx => ⟨map X hx.1, (rel X hx.1).mpr hx.2⟩
    · exact fun X Y hx hy => inj X Y hx.1 hy.1
    · intro q'
      obtain ⟨p', e⟩ := pull q'
      exact ⟨p', fun X hx => e X hx.1⟩

/-- With just one clique member left the transfer is an ordinary renaming. -/
theorem single (t : Tree h Q) (clean : ∀ X, P X → Clean x [c] X)
    (lift : Lifts [c] x P Q) : Tree h P := by
  have hc : c ∈ [c] := by simp
  have r : ∀ X, P X → Realizes [c] x c X (expand [c] x c X) :=
    fun X hx => realizes_expand (by simp) (clean X hx)
  refine transfer (expand [c] x c) t (fun X hx => lift X hx c hc _ (r X hx)) ?_ ?_
  · intro X Y hx hy e
    refine (List.perm_ext_iff_of_nodup (clean X hx).1 (clean Y hy).1).mpr ?_
    intro i
    by_cases ix : i = x
    · subst i
      exact ((r X hx).status (clean X hx) hc).symm.trans
        (e.mem_iff.trans ((r Y hy).status (clean Y hy) hc))
    by_cases ic : i = c
    · subst i
      exact iff_of_false (fun cx => ix ((clean X hx).2 c hc cx))
        (fun cy => ix ((clean Y hy).2 c hc cy))
    · have eq := e.mem_iff (a := i)
      simpa [(r X hx).2, (r Y hy).2, ix, ic] using eq
  · intro q
    refine ⟨(q.filter (· != x)) ++ (if c ∈ q then [x] else []), ?_⟩
    intro X hx
    constructor
    · rintro ⟨i, iy, iq⟩
      rcases ((r X hx).2 i).mp iy with ⟨im, ne⟩ | ⟨ic, ne | xm⟩
      · exact ⟨i, im, List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨iq, bne_iff_ne.mpr ne⟩))⟩
      · exact False.elim (ne (List.mem_singleton.mp ic))
      · have cq : c ∈ q := List.mem_singleton.mp ic ▸ iq
        exact ⟨x, xm, List.mem_append.mpr (.inr (by simp [cq]))⟩
    · rintro ⟨i, ix, im⟩
      rcases List.mem_append.mp im with hq | hq
      · obtain ⟨iq, ine⟩ := List.mem_filter.mp hq
        exact ⟨i, ((r X hx).2 i).mpr (.inl ⟨ix, bne_iff_ne.mp ine⟩), iq⟩
      · split at hq
        · rename_i cq
          exact ⟨c, ((r X hx).status (clean X hx) hc).mpr (List.mem_singleton.mp hq ▸ ix), cq⟩
        · contradiction

end HHW.Clique
