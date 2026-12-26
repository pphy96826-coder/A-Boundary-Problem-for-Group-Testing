import Clique.Exchange

namespace HHW.Clique

open Lower

variable {x h : Nat} {C X Y q : List Nat} {P Q : List Nat → Prop}

/-- With at least two clique members, a good compressed label supplies two
    distinct realizations and thus cannot reach a common leaf. -/
private theorem terminal (nd : C.Nodup) (many : 2 ≤ C.length)
    (clean : ∀ X, P X → Clean x C X) (lift : Lifts C x P Q)
    (one : ∀ X Y, Q X → Q Y → X.Perm Y) : ∀ X, P X → x ∈ X := by
  intro X px
  obtain ⟨a, c, ha, hc, ne⟩ : ∃ a c, a ∈ C ∧ c ∈ C ∧ a ≠ c := by
    match C with
    | [] => simp at many
    | [_] => simp at many
    | a :: c :: L =>
      exact ⟨a, c, .head _, .tail _ (.head _),
        fun e => (List.nodup_cons.mp nd).1 (e ▸ List.mem_cons_self)⟩
  have ra := realizes_expand (c := a) nd (clean X px)
  have rc := realizes_expand (c := c) nd (clean X px)
  have e := one _ _ (lift X px a ha _ ra) (lift X px c hc _ rc)
  apply (ra.status (clean X px) ha).mp
  exact e.mem_iff.mpr ((rc.2 a).mpr (.inr ⟨ha, .inl ne⟩))

/-- A tree can expose a first query even if its root is already a leaf. -/
private theorem root (t : Tree (h+1) Q) : ∃ q,
    Tree h (fun Y => Q Y ∧ ¬ Touch q Y) ∧ Tree h (fun Y => Q Y ∧ Touch q Y) := by
  cases t with
  | leaf one =>
    exact ⟨[], .leaf (fun Y Z hy hz => one _ _ hy.1 hz.1),
      .leaf (fun Y Z hy hz => one _ _ hy.1 hz.1)⟩
  | ask q no yes => exact ⟨q, no, yes⟩

/-- Simulation of the original tree. A query meeting a clique of size
    at least two can always be answered positively by fixing a tested
    clique member defective. Outside queries preserve the exchange rule.

    The second conclusion controls truncation of the natural subtraction.
    When it could be strict, every compressed input has x defective and
    the exchange rule shows that the compressed family is already resolved.
-/
theorem compress_exchange (t : Tree h Q) (nd : C.Nodup) (pos : 1 ≤ C.length)
    (clean : ∀ X, P X → Clean x C X) (closed : Exchange x P) (lift : Lifts C x P Q) :
    Tree (h - (C.length - 1)) P ∧ (∀ X, P X → x ∉ X → C.length - 1 ≤ h) := by
  induction h generalizing C P Q with
  | zero =>
    by_cases one : C.length = 1
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp one
      exact ⟨single t clean lift, by simp⟩
    cases t with
    | leaf unique =>
      have all := terminal nd (by omega) clean lift unique
      exact ⟨.leaf (fun _ _ => closed.unique all),
        fun X hx out => False.elim (out (all _ hx))⟩
  | succ h ih =>
    by_cases one : C.length = 1
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp one
      exact ⟨single t clean lift, by simp⟩
    obtain ⟨q, no, yes⟩ := root t
    by_cases hit : Touch q C
    · obtain ⟨a, ac, aq⟩ := hit
      let R := fun Y => Q (a :: Y)
      have sub : Tree h R := Pair.simulate_a (a := a) yes
        (fun Y hy => ⟨hy, Pair.touch_cons.mpr (.inl aq)⟩)
      have ok : ∀ X, P X → Clean x (C.erase a) X :=
        fun X hx => ⟨(clean X hx).1, fun i hi => (clean X hx).2 i (List.erase_subset hi)⟩
      have lifts : Lifts (C.erase a) x P R := by
        intro X hx c hc Y ry
        exact lift X hx c (List.erase_subset hc) _ (ry.restore nd ac (clean X hx) hc)
      have len := List.length_erase_of_mem ac
      obtain ⟨tr, le⟩ := ih sub (nd.erase a) (by omega) ok closed lifts
      rw [show h - ((C.erase a).length - 1) = h+1 - (C.length - 1) by omega] at tr
      exact ⟨tr, fun X hx out => by have := le X hx out; omega⟩
    · let p := q.filter (· != x)
      have xp : x ∉ p := by simp [p]
      have down : Lifts C x (fun X => P X ∧ ¬ Touch p X)
          (fun Y => Q Y ∧ ¬ Touch q Y) :=
        fun X hx c hc Y ry => ⟨lift X hx.1 c hc Y ry, mt (ry.outside hit).mp hx.2⟩
      have up : Lifts C x (fun X => P X ∧ Touch p X)
          (fun Y => Q Y ∧ Touch q Y) :=
        fun X hx c hc Y ry => ⟨lift X hx.1 c hc Y ry, (ry.outside hit).mpr hx.2⟩
      obtain ⟨lower, l⟩ := ih no nd pos (fun X hx => clean X hx.1)
        (closed.no p) down
      obtain ⟨upper, u⟩ := ih yes nd pos (fun X hx => clean X hx.1)
        (closed.yes xp) up
      have le : ∀ X, P X → x ∉ X → C.length - 1 ≤ h := by
        intro X hx out
        by_cases m : Touch p X
        · exact u X ⟨hx, m⟩ out
        · exact l X ⟨hx, m⟩ out
      refine ⟨?_, fun X hx out => Nat.le_succ_of_le (le X hx out)⟩
      by_cases enough : C.length - 1 ≤ h
      · rw [show h+1 - (C.length - 1) = h - (C.length - 1) + 1 by omega]
        exact .ask p lower upper
      · have all : ∀ X, P X → x ∈ X := by
          intro X hx
          by_cases m : x ∈ X
          · exact m
          · exact False.elim (enough (le X hx m))
        exact .leaf (fun _ _ => closed.unique all)

/-- The version using the usual positive-pair exchange rule. -/
theorem compress (t : Tree h Q) (nd : C.Nodup) (pos : 1 ≤ C.length)
    (clean : ∀ X, P X → Clean x C X) (closed : Pair.Closed x P) (lift : Lifts C x P Q) :
    Tree (h - (C.length - 1)) P ∧ (∀ X, P X → x ∉ X → C.length - 1 ≤ h) :=
  compress_exchange t nd pos clean (exchange_of_closed closed (fun X hx => (clean X hx).1)) lift

#print axioms compress_exchange
#print axioms compress

end HHW.Clique
