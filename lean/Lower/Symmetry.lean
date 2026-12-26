import Lower.Rename

namespace HHW.Lower

variable {a b h d : Nat} {U q p : List Nat} {R : List (List Nat)}

private def exchange (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

private theorem exchange_twice (a b x : Nat) :
    exchange a b (exchange a b x) = x := by
  by_cases e : x = a
  · subst x
    by_cases f : b = a <;> simp [exchange, f]
  · by_cases f : x = b
    · subst x
      simp [exchange, e]
    · simp [exchange, e, f]

private theorem exchange_nodup (a b : Nat) (hu : U.Nodup) :
    (U.map (exchange a b)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ hu
  intro x y hxy heq
  apply hxy
  simpa only [exchange_twice] using congrArg (exchange a b) heq

private theorem exchange_subset (hab : a ∈ p ↔ b ∈ p) :
    p.map (exchange a b) ⊆ p := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  unfold exchange
  split
  · subst y
    exact hab.mp hy
  · split
    · subst y
      exact hab.mpr hy
    · exact hy

/-- Moving a query within an incidence class preserves both subtrees. -/
private theorem exchange_split (hu : U.Nodup) (ha : a ∈ U) (hb : b ∈ U)
    (same : ∀ p ∈ R, a ∈ p ↔ b ∈ p) (t : Split h U d R q) :
    Split h U d R (q.map (exchange a b)) := by
  have hu' := exchange_subset (a := a) (b := b) (p := U) (iff_of_true ha hb)
  constructor
  · refine renameSolve (exchange a b) (exchange_nodup _ _ (hu.sublist List.filter_sublist))
      ?_ (fun p hp => ⟨p, hp, exchange_subset (same p hp)⟩) t.1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hyu, hyn⟩ := List.mem_filter.mp hy
    refine List.mem_filter.mpr ⟨hu' (List.mem_map_of_mem hyu), decide_eq_true ?_⟩
    intro hq
    exact (of_decide_eq_true hyn) (List.mem_map.mpr ⟨_, hq, exchange_twice a b y⟩)
  · refine renameSolve (exchange a b) (exchange_nodup _ _ hu) hu' ?_ t.2
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨_, List.mem_cons_self, ?_⟩
      rw [List.map_map]
      have heq : exchange a b ∘ exchange a b = id := funext (exchange_twice a b)
      rw [heq, List.map_id]
      exact List.Subset.refl _
    · exact ⟨p, List.mem_cons_of_mem _ hp, exchange_subset (same p hp)⟩

private theorem exchange_sum (hab : a < b) (ha : a ∉ q) :
    (q.map (exchange a b)).sum ≤ q.sum ∧
    (b ∈ q → (q.map (exchange a b)).sum < q.sum) := by
  induction q with
  | nil => simp
  | cons x q ih =>
    have hxa : x ≠ a := fun e => ha (List.mem_cons.mpr (.inl e.symm))
    obtain ⟨le, lt⟩ := ih (fun h => ha (List.mem_cons.mpr (.inr h)))
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases hxb : x = b
    · have ex : exchange a b x = a := by simp [exchange, hxb, Nat.ne_of_gt hab]
      rw [ex, hxb]
      omega
    · have ex : exchange a b x = x := by simp [exchange, hxa, hxb]
      rw [ex]
      exact ⟨Nat.add_le_add_left le x, fun h =>
        Nat.add_lt_add_left (lt (h.resolve_left (Ne.symm hxb))) x⟩

private theorem least_query (P : List Nat → Prop) (q : List Nat) (ok : P q) :
    ∃ r, P r ∧ ∀ s, P s → ¬ s.sum < r.sum := by
  classical
  by_cases h : ∃ s, P s ∧ s.sum < q.sum
  · obtain ⟨s, hs, hlt⟩ := h
    exact least_query P s hs
  · exact ⟨q, ok, fun s hs hlt => h ⟨s, hs, hlt⟩⟩
termination_by q.sum

/-- Among all queries admitting both subtrees, minimize the sum of the labels.
    Every class must then be represented by an initial segment. -/
theorem canonical_split (hu : U.Nodup) (sub : q ⊆ U) (t : Split h U d R q) :
    ∃ r, r ⊆ U ∧ Canon U R r ∧ Split h U d R r := by
  obtain ⟨r, ⟨hr, tr⟩, least⟩ :=
    least_query (fun s => s ⊆ U ∧ Split h U d R s) q ⟨sub, t⟩
  refine ⟨r, hr, ?_, tr⟩
  intro a ha b hb hab same hbr
  apply Classical.byContradiction
  intro har
  have sub' : r.map (exchange a b) ⊆ U :=
    (List.map_subset _ hr).trans (exchange_subset (iff_of_true ha hb))
  exact least _ ⟨sub', exchange_split hu ha hb same tr⟩ ((exchange_sum hab har).2 hbr)

end HHW.Lower
