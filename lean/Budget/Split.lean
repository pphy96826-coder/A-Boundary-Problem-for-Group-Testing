import Budget.Step

/-!
# First-query reductions

A change of labels preserves query length. We remove the items of a
negative pool one at a time by interchanging the item to be removed with
the last label. On a positive branch it suffices to keep two queried items
and contract that pair. Both reductions retain the subtree's budget.
-/

namespace HHW.Budget

open Lower (Touch Valid)

namespace Split

variable {a b d h m n : Nat} {P Q : List Nat → Prop} {q X : List Nat}

def swap (a b i : Nat) : Nat :=
  if i = a then b else if i = b then a else i

theorem inv (a b i : Nat) : swap a b (swap a b i) = i := by
  unfold swap
  repeat
    first | omega | split

theorem in_range {i : Nat} (ha : a ∈ List.range (n+1)) (hi : i ∈ List.range (n+1)) :
    swap a n i ∈ List.range (n+1) := by
  simp only [List.mem_range] at *
  unfold swap
  split <;> first | omega | (split <;> omega)

theorem into_smaller {i : Nat} (ha : a ∈ List.range (n+1))
    (hi : i ∈ List.range (n+1)) (ne : i ≠ a) : swap a n i ∈ List.range n := by
  simp only [List.mem_range] at *
  unfold swap
  split <;> first | omega | (split <;> omega)

theorem nodup_swap (a b : Nat) (nd : X.Nodup) : (X.map (swap a b)).Nodup := by
  apply List.pairwise_map.mpr
  apply nd.imp
  intro i j ne eq
  have e := congrArg (swap a b) eq
  rw [inv, inv] at e
  exact ne e

theorem swap_twice (a b : Nat) (X : List Nat) :
    (X.map (swap a b)).map (swap a b) = X := by
  simp [List.map_map, Function.comp_def, inv]

theorem touch_swap (a b : Nat) : Touch q (X.map (swap a b)) ↔ Touch (q.map (swap a b)) X := by
  constructor
  · rintro ⟨i, ix, iq⟩
    obtain ⟨j, jx, rfl⟩ := List.mem_map.mp ix
    exact ⟨j, jx, List.mem_map.mpr ⟨_, iq, inv ..⟩⟩
  · rintro ⟨i, ix, iq⟩
    obtain ⟨j, jq, rfl⟩ := List.mem_map.mp iq
    exact ⟨j, List.mem_map.mpr ⟨_, ix, inv ..⟩, jq⟩

theorem swapTree (a b : Nat) (t : Tree m h P)
    (ok : ∀ X, Q X → P (X.map (swap a b))) : Tree m h Q := by
  induction t generalizing Q with
  | leaf one =>
    apply Tree.leaf
    intro X Y hx hy
    have p := (one _ _ (ok X hx) (ok Y hy)).map (swap a b)
    simpa only [swap_twice] using p
  | ask r cost small _ _ no yes =>
    refine .ask (r.map (swap a b)) cost (by rwa [List.length_map]) (no ?_) (yes ?_)
    · exact fun X hx => ⟨ok X hx.1, mt (touch_swap a b).mp hx.2⟩
    · exact fun X hx => ⟨ok X hx.1, (touch_swap a b).mpr hx.2⟩

theorem swap_valid (ha : a ∈ List.range (n+1))
    (nd : X.Nodup) (sub : X ⊆ List.range (n+1)) (len : X.length = d) :
    Valid (List.range (n+1)) d [] (X.map (swap a n)) := by
  refine ⟨nodup_swap _ _ nd, ?_, by simp [len], by simp⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact in_range ha (sub hj)

theorem negative (sub : q ⊆ List.range n) (nd : q.Nodup)
    (t : Tree m h (fun X => Valid (List.range n) d [] X ∧ ¬ Touch q X)) :
    Solvable m (n-q.length) d h := by
  induction n generalizing q with
  | zero =>
    have le := nd.length_le_of_subset sub
    simp only [List.length_range, Nat.le_zero, List.length_eq_zero_iff] at le
    subst q
    exact t.mono (fun _ hx => ⟨hx, by simp [Touch]⟩)
  | succ n ih =>
    cases q with
    | nil => exact t.mono (fun _ hx => ⟨hx, by simp [Touch]⟩)
    | cons a r =>
      obtain ⟨ha, hr⟩ := List.cons_subset.mp sub
      obtain ⟨ar, nr⟩ := List.nodup_cons.mp nd
      have sub' : r.map (swap a n) ⊆ List.range n := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        exact into_smaller ha (hr hj) (by rintro rfl; exact ar hj)
      rw [List.length_cons, Nat.succ_sub_succ_eq_sub, ← List.length_map (swap a n) (as := r)]
      apply ih sub' (nodup_swap _ _ nr)
      apply swapTree a n t
      rintro X ⟨⟨nx, sx, lx, _⟩, miss⟩
      refine ⟨swap_valid ha nx (fun _ hi =>
        List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp (sx hi)))) lx, ?_⟩
      rw [touch_swap, List.map_cons, Lower.Pair.cons_touch]
      rintro (mem | hit)
      · simp only [swap] at mem
        exact Nat.lt_irrefl _ (List.mem_range.mp (sx mem))
      · exact miss hit

theorem positive (hd : d+1 < n+1) (sub : q ⊆ List.range (n+1)) (nd : q.Nodup)
    (len : 2 ≤ q.length)
    (t : Tree m h (fun X => Valid (List.range (n+1)) (d+1) [] X ∧ Touch q X)) :
    ∃ k, h = k+1 ∧ Solvable m n d k := by
  match q with
  | [] => simp at len
  | [_] => simp at len
  | a :: b :: r =>
    have ha := sub (List.mem_cons_self ..)
    have hb := sub (List.Mem.tail _ (List.mem_cons_self ..))
    have ne : b ≠ a := by
      rintro rfl
      exact (List.nodup_cons.mp nd).1 (List.mem_cons_self ..)
    apply Contract.compressLast hd (List.mem_range.mp (into_smaller ha hb ne))
    apply swapTree a n t
    rintro X ⟨nx, sx, lx, ps⟩
    refine ⟨swap_valid ha nx sx lx, ?_⟩
    rw [touch_swap, List.map_cons, List.map_cons]
    obtain ⟨i, ix, iq⟩ := ps _ (List.mem_cons_self ..)
    refine ⟨i, ix, ?_⟩
    rw [show swap a n a = n by simp [swap]]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at iq ⊢
    exact iq.imp_right Or.inl

end Split

/-- The effective size `q` counts distinct in-range labels. The residual
    budget `c` must drop for a large test, and a positive answer to any
    nonsingleton admits one further unit of height reduction. -/
theorem first {b n d h : Nat} (hd : d+1 < n+1) (s : Solvable b (n+1) (d+1) (h+1)) :
    ∃ c q, c ≤ b ∧ (q ≤ 2 ∨ c < b) ∧ Solvable c (n+1-q) (d+1) h ∧
      (2 ≤ q → ∃ k, h = k+1 ∧ Solvable c n d k) := by
  cases s with
  | leaf one =>
    obtain ⟨_, hk, _⟩ := compressFull hd (.leaf one : Tree b 0 _)
    omega
  | @ask _ c _ _ p cost small no yes =>
    let q := (List.range (n+1)).filter (fun i => i ∈ p)
    have sub : q ⊆ List.range (n+1) := (List.filter_sublist ..).subset
    have nd : q.Nodup := List.nodup_range.sublist (List.filter_sublist ..)
    have qp : q ⊆ p := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
    refine ⟨c, q.length, cost, small.imp_left (Nat.le_trans (nd.length_le_of_subset qp) ·), ?_, ?_⟩
    · apply Split.negative sub nd
      apply no.mono
      rintro X ⟨hx, miss⟩
      refine ⟨hx, ?_⟩
      rintro ⟨i, ix, ip⟩
      exact miss ⟨i, ix, List.mem_filter.mpr ⟨hx.2.1 ix, decide_eq_true ip⟩⟩
    · intro len
      apply Split.positive hd sub nd len
      apply yes.mono
      rintro X ⟨hx, i, ix, iq⟩
      exact ⟨hx, i, ix, qp iq⟩

end HHW.Budget
