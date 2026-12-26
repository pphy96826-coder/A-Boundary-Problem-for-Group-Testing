import Lower.Base
namespace HHW.Lower
variable {V X Y : List Nat} {f : Nat → Nat}

private theorem inverse_on (hn : (V.map f).Nodup) :
    ∃ g : Nat → Nat, ∀ x ∈ V, g (f x) = x := by
  induction V with
  | nil => exact ⟨id, by simp⟩
  | cons a V ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨g, hg⟩ := ih hn.2
    refine ⟨fun b => if b = f a then a else g b, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact if_pos rfl
    · have hne : f x ≠ f a := fun heq => hn.1 (List.mem_map.mpr ⟨x, hx, heq⟩)
      exact (if_neg hne).trans (hg x hx)

private theorem map_back {g : Nat → Nat} (hg : ∀ x ∈ V, g (f x) = x) (hX : X ⊆ V) :
    (X.map f).map g = X := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) fun a h => hg a (hX h)).trans (List.map_id X)

private theorem nodup_map_of_subset (hn : (V.map f).Nodup) (hX : X ⊆ V) (h : X.Nodup) :
    (X.map f).Nodup := by
  obtain ⟨g, hg⟩ := inverse_on hn
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ h
  intro a b ha hb hab heq
  exact hab (((hg a (hX ha)).symm.trans (congrArg g heq)).trans (hg b (hX hb)))

private theorem perm_of_map (hn : (V.map f).Nodup) (hX : X ⊆ V) (hY : Y ⊆ V)
    (hp : (X.map f).Perm (Y.map f)) : X.Perm Y := by
  obtain ⟨g, hg⟩ := inverse_on hn
  have hh := hp.map g
  rw [map_back hg hX, map_back hg hY] at hh
  exact hh

variable {U : List Nat} {R S : List (List Nat)} {h d : Nat}

/-- A query on renamed items is answered by its inverse image on the original universe. -/
private theorem touch_preimage (q : List Nat) (hX : X ⊆ V) :
    Touch (V.filter fun a => f a ∈ q) X ↔ Touch q (X.map f) := by
  constructor
  · rintro ⟨a, ha, hp⟩
    exact ⟨f a, List.mem_map_of_mem ha, of_decide_eq_true (List.mem_filter.mp hp).2⟩
  · rintro ⟨b, hb, hq⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨a, ha, List.mem_filter.mpr ⟨hX ha, decide_eq_true hq⟩⟩

private theorem tree_preimage {P Q : List Nat → Prop}
    (hn : (V.map f).Nodup) (t : Tree h P)
    (sub : ∀ X, Q X → X ⊆ V ∧ P (X.map f)) : Tree h Q := by
  induction t generalizing Q with
  | leaf one =>
    refine .leaf ?_
    intro X Y hX hY
    obtain ⟨hx, px⟩ := sub X hX
    obtain ⟨hy, py⟩ := sub Y hY
    exact perm_of_map hn hx hy (one _ _ px py)
  | ask q _ _ ih₀ ih₁ =>
    refine .ask (V.filter fun a => f a ∈ q) (ih₀ ?_) (ih₁ ?_)
    · rintro X ⟨hX, no⟩
      obtain ⟨hx, px⟩ := sub X hX
      exact ⟨hx, px, fun hy => no ((touch_preimage q hx).mpr hy)⟩
    · rintro X ⟨hX, yes⟩
      obtain ⟨hx, px⟩ := sub X hX
      exact ⟨hx, px, (touch_preimage q hx).mp yes⟩

/-- Restrict an existing tree to candidates embedded by an injective relabeling.
    Every old positive requirement must follow from some new positive pool. -/
theorem renameSolve (f : Nat → Nat) (hN : (V.map f).Nodup) (hV : V.map f ⊆ U)
    (hR : ∀ p ∈ R, ∃ s ∈ S, s.map f ⊆ p)
    (hSol : Solve h U d R) : Solve h V d S := by
  apply tree_preimage hN hSol
  rintro X ⟨hn, hx, hlen, hr⟩
  refine ⟨hx, nodup_map_of_subset hN hx hn, (List.map_subset f hx).trans hV,
    (List.length_map f).trans hlen, ?_⟩
  intro p hp
  obtain ⟨s, hs, hsp⟩ := hR p hp
  obtain ⟨a, ha, hsa⟩ := hr s hs
  exact ⟨f a, List.mem_map_of_mem ha, hsp (List.mem_map_of_mem hsa)⟩

/-- The identity relabeling needs no assumption on duplicate labels in the universe. -/
theorem weakenSolve (hV : V ⊆ U) (hR : ∀ p ∈ R, ∃ s ∈ S, s ⊆ p)
    (hSol : Solve h U d R) : Solve h V d S := by
  apply Tree.mono hSol
  rintro X ⟨hn, hx, hlen, hr⟩
  refine ⟨hn, hx.trans hV, hlen, ?_⟩
  intro p hp
  obtain ⟨s, hs, hsp⟩ := hR p hp
  obtain ⟨a, ha, hsa⟩ := hr s hs
  exact ⟨a, ha, hsp hsa⟩

def renameOK (f : Nat → Nat) (U : List Nat) (R : List (List Nat))
    (V : List Nat) (S : List (List Nat)) : Bool :=
  decide ((V.map f).Nodup ∧ V.map f ⊆ U ∧ ∀ p ∈ R, ∃ s ∈ S, s.map f ⊆ p)

def weakenOK (U : List Nat) (R : List (List Nat)) (V : List Nat) (S : List (List Nat)) : Bool :=
  decide (V ⊆ U ∧ ∀ p ∈ R, ∃ s ∈ S, s ⊆ p)

theorem renameOK_sound (hOK : renameOK f U R V S = true)
    (hSol : Solve h U d R) : Solve h V d S := by
  unfold renameOK at hOK
  obtain ⟨hn, hv, hr⟩ := of_decide_eq_true hOK
  exact renameSolve f hn hv hr hSol

theorem weakenOK_sound (hOK : weakenOK U R V S = true)
    (hSol : Solve h U d R) : Solve h V d S := by
  unfold weakenOK at hOK
  obtain ⟨hv, hr⟩ := of_decide_eq_true hOK
  exact weakenSolve hv hr hSol

end HHW.Lower
