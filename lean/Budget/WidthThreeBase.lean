import Budget.CapStep
import Budget.EightUseful
import Lower.Witness

/-! First-query reductions inside an arbitrary family of positive pools.
    In particular, shrinking the universe or changing labels must preserve
    the width and the number of queries charged to the path. -/
namespace HHW.Budget.WidthThree.Engine

open Lower (Valid Touch avoid Canon Claim Witness)
variable {W a b c d h : Nat} {U V p q X lo hi : List Nat} {R S : List (List Nat)}
    {f : Nat → Nat}

def Solve (W c h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) :=
  CappedTree W c h (Valid U d R)

variable {P Q : List Nat → Prop}

/-- An embedding with a left inverse on V. Queries are pulled back by
    deleting labels outside the image and mapping the others. -/
theorem relabel (f g : Nat → Nat) (fg : ∀ i ∈ V, g (f i) = i)
    (t : CappedTree W b h P) (sub : ∀ X, Q X → X ⊆ V ∧ P (X.map f)) : CappedTree W b h Q := by
  have back {X : List Nat} (sx : X ⊆ V) : (X.map f).map g = X := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun i hi => fg i (sx hi))).trans (List.map_id X)
  induction t generalizing Q with
  | leaf one =>
    apply CappedTree.leaf
    intro X Y hx hy
    obtain ⟨sx,px⟩ := sub X hx
    obtain ⟨sy,py⟩ := sub Y hy
    have eq := (one _ _ px py).map g
    rwa [back sx, back sy] at eq
  | ask r width cost small _ _ no yes =>
    let q := (r.filter fun i => f (g i) == i).map g
    have le : q.length ≤ r.length := by
      unfold q
      rw [List.length_map]
      exact List.length_filter_le ..
    have pull {X : List Nat} (sx : X ⊆ V) : Touch q X ↔ Touch r (X.map f) := by
      constructor
      · rintro ⟨i,ix,iq⟩
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp iq
        obtain ⟨jr,eq⟩ := List.mem_filter.mp hj
        exact ⟨j, List.mem_map.mpr ⟨_,ix,beq_iff_eq.mp eq⟩, jr⟩
      · rintro ⟨j,jx,jr⟩
        obtain ⟨i,ix,rfl⟩ := List.mem_map.mp jx
        have inv := fg i (sx ix)
        exact ⟨i,ix,List.mem_map.mpr ⟨_,List.mem_filter.mpr
          ⟨jr,beq_iff_eq.mpr (congrArg f inv)⟩, inv⟩⟩
    refine .ask q (Nat.le_trans le width) cost (small.imp_left (Nat.le_trans le ·)) (no ?_) (yes ?_)
    · rintro X ⟨hx,miss⟩
      have a := sub X hx
      exact ⟨a.1,a.2,mt (pull a.1).mpr miss⟩
    · rintro X ⟨hx,hit⟩
      have a := sub X hx
      exact ⟨a.1,a.2,(pull a.1).mp hit⟩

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

private theorem nodup_map_of_subset (hn : (V.map f).Nodup) (hX : X ⊆ V) (h : X.Nodup) :
    (X.map f).Nodup := by
  obtain ⟨g, hg⟩ := inverse_on hn
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ h
  intro a b ha hb hab heq
  exact hab (((hg a (hX ha)).symm.trans (congrArg g heq)).trans (hg b (hX hb)))

/-- Restrict an existing tree to candidates embedded by an injective relabeling.
    Every old positive requirement must follow from some new positive pool. -/
theorem renameSolve (f : Nat → Nat) (hN : (V.map f).Nodup) (hV : V.map f ⊆ U)
    (hR : ∀ p ∈ R, ∃ s ∈ S, s.map f ⊆ p)
    (hSol : Solve W c h U d R) : Solve W c h V d S := by
  obtain ⟨g, hg⟩ := inverse_on hN
  apply relabel f g hg hSol
  rintro X ⟨hn, hx, hlen, hr⟩
  refine ⟨hx, nodup_map_of_subset hN hx hn, (List.map_subset f hx).trans hV,
    (List.length_map f).trans hlen, ?_⟩
  intro p hp
  obtain ⟨s, hs, hsp⟩ := hR p hp
  obtain ⟨a, ha, hsa⟩ := hr s hs
  exact ⟨f a, List.mem_map_of_mem ha, hsp (List.mem_map_of_mem hsa)⟩

/-- The identity relabeling needs no assumption on duplicate labels in the universe. -/
theorem weakenSolve (hV : V ⊆ U) (hR : ∀ p ∈ R, ∃ s ∈ S, s ⊆ p)
    (hSol : Solve W c h U d R) : Solve W c h V d S := by
  apply CappedTree.mono hSol
  rintro X ⟨hn, hx, hlen, hr⟩
  refine ⟨hn, hx.trans hV, hlen, ?_⟩
  intro p hp
  obtain ⟨s, hs, hsp⟩ := hR p hp
  obtain ⟨a, ha, hsa⟩ := hr s hs
  exact ⟨a, ha, hsp hsa⟩


theorem renameOK_sound (hOK : Lower.renameOK f U R V S = true)
    (hSol : Solve W c h U d R) : Solve W c h V d S := by
  unfold Lower.renameOK at hOK
  obtain ⟨hn, hv, hr⟩ := of_decide_eq_true hOK
  exact renameSolve f hn hv hr hSol

def Fork (W : Nat) (c h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) (q : List Nat) : Prop :=
  Solve W c h (avoid U q) d R ∧ Solve W c h U d (q :: R)

theorem first_fork (hu : U.Nodup) (t : Solve W b (h+1) U d R) :
    ∃ c q, q.length ≤ W ∧ c ≤ b ∧ (q.length ≤ 2 ∨ c < b) ∧ q ⊆ U ∧ Fork W c h U d R q := by
  cases t with
  | leaf one =>
    refine ⟨b, [], Nat.zero_le _, Nat.le_refl _, Or.inl (by decide), List.nil_subset U, ?_, ?_⟩
    · exact weakenSolve (U := U) (fun _ ha => (List.mem_filter.mp ha).1)
        (fun p hp => ⟨p, hp, List.Subset.refl p⟩) (.leaf one)
    · refine CappedTree.leaf ?_
      rintro X _ hx _
      obtain ⟨a, _, ha⟩ := hx.2.2.2 [] (List.mem_cons_self ..)
      contradiction
  | @ask _ c _ _ p width cost small no yes =>
    let q := U.filter (fun i => i ∈ p)
    have sub : q ⊆ U := (List.filter_sublist ..).subset
    have nd : q.Nodup := hu.sublist (List.filter_sublist ..)
    have qp : q ⊆ p := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
    refine ⟨c, q, Nat.le_trans (nd.length_le_of_subset qp) width, cost, small.imp_left (Nat.le_trans (nd.length_le_of_subset qp) ·),
      sub, no.mono ?_, yes.mono ?_⟩
    · intro X hx
      have hsub : X ⊆ U := fun _ ha => (List.mem_filter.mp (hx.2.1 ha)).1
      refine ⟨⟨hx.1, hsub, hx.2.2⟩, ?_⟩
      rintro ⟨a, hax, hap⟩
      exact of_decide_eq_true (List.mem_filter.mp (hx.2.1 hax)).2
        (List.mem_filter.mpr ⟨hsub hax, decide_eq_true hap⟩)
    · intro X hx
      obtain ⟨a, hax, haq⟩ := hx.2.2.2 q (List.mem_cons_self ..)
      exact ⟨⟨hx.1, hx.2.1, hx.2.2.1, fun r hr => hx.2.2.2 r (.tail _ hr)⟩,
        a, hax, qp haq⟩

theorem Fork.neg (s : Fork W c h U d R q) (hi' : q ⊆ hi) : Solve W c h (avoid U hi) d R := by
  refine weakenSolve ?_ (fun p hp => ⟨p, hp, List.Subset.refl p⟩) s.1
  intro a ha
  obtain ⟨hu, notIn⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨hu, decide_eq_true (fun hq => of_decide_eq_true notIn (hi' hq))⟩

theorem Fork.pos (s : Fork W c h U d R q) (lo' : lo ⊆ q) : Solve W c h U d (lo :: R) := by
  refine weakenSolve (List.Subset.refl U) ?_ s.2
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hr
  · exact ⟨lo, .head _, lo'⟩
  · exact ⟨p, .tail _ hr, List.Subset.refl p⟩

private theorem exchange_subset (hab : a ∈ p ↔ b ∈ p) :
    p.map (Split.swap a b) ⊆ p := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  unfold Split.swap
  split
  · subst y
    exact hab.mp hy
  · split
    · subst y
      exact hab.mpr hy
    · exact hy

/-- Moving a query within an incidence class preserves both subtrees. -/
private theorem exchange_split (hu : U.Nodup) (ha : a ∈ U) (hb : b ∈ U)
    (same : ∀ p ∈ R, a ∈ p ↔ b ∈ p) (t : Fork W c h U d R q) :
    Fork W c h U d R (q.map (Split.swap a b)) := by
  have hu' := exchange_subset (a := a) (b := b) (p := U) (iff_of_true ha hb)
  constructor
  · refine renameSolve (Split.swap a b) (Split.nodup_swap _ _ (hu.sublist List.filter_sublist))
      ?_ (fun p hp => ⟨p, hp, exchange_subset (same p hp)⟩) t.1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hyu, hyn⟩ := List.mem_filter.mp hy
    refine List.mem_filter.mpr ⟨hu' (List.mem_map_of_mem hyu), decide_eq_true ?_⟩
    intro hq
    exact (of_decide_eq_true hyn) (List.mem_map.mpr ⟨_, hq, Split.inv a b y⟩)
  · refine renameSolve (Split.swap a b) (Split.nodup_swap _ _ hu) hu' ?_ t.2
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨_, List.mem_cons_self, ?_⟩
      rw [List.map_map]
      have heq : Split.swap a b ∘ Split.swap a b = id := funext (Split.inv a b)
      rw [heq, List.map_id]
      exact List.Subset.refl _
    · exact ⟨p, List.mem_cons_of_mem _ hp, exchange_subset (same p hp)⟩

private theorem exchange_sum (hab : a < b) (ha : a ∉ q) :
    (q.map (Split.swap a b)).sum ≤ q.sum ∧
    (b ∈ q → (q.map (Split.swap a b)).sum < q.sum) := by
  induction q with
  | nil => simp
  | cons x q ih =>
    have hxa : x ≠ a := fun e => ha (List.mem_cons.mpr (.inl e.symm))
    obtain ⟨le, lt⟩ := ih (fun h => ha (List.mem_cons.mpr (.inr h)))
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases hxb : x = b
    · have ex : Split.swap a b x = a := by simp [Split.swap, hxb, Nat.ne_of_gt hab]
      rw [ex, hxb]
      omega
    · have ex : Split.swap a b x = x := by simp [Split.swap, hxa, hxb]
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


/-- Canonicalization preserves the effective query length, hence the
    available budget for its two children. -/
theorem canonical_fork (hu : U.Nodup) (sub : q ⊆ U) (t : Fork W c h U d R q) :
    ∃ r, r ⊆ U ∧ Canon U R r ∧ r.length = q.length ∧ Fork W c h U d R r := by
  obtain ⟨r, ⟨hr, size, tr⟩, least⟩ :=
    least_query (fun s => s ⊆ U ∧ s.length = q.length ∧ Fork W c h U d R s) q ⟨sub, rfl, t⟩
  refine ⟨r, hr, ?_, size, tr⟩
  intro a ha b hb hab same hbr
  apply Classical.byContradiction
  intro har
  have sub' : r.map (Split.swap a b) ⊆ U :=
    (List.map_subset _ hr).trans (exchange_subset (iff_of_true ha hb))
  exact least _ ⟨sub', (List.length_map _).trans size, exchange_split hu ha hb same tr⟩
    ((exchange_sum hab har).2 hbr)

end HHW.Budget.WidthThree.Engine
