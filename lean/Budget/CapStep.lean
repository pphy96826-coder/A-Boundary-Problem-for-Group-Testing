import Budget.NineCap
import Budget.Split

/-!
# Compression with simultaneous pathwise and width bounds

The two realizations of a marked pair in `Lower.Pair` pull each query back
to a constant or a query of equal length. This preserves the two bounds
under contraction, and relabelling is another instance of the same rule.
-/

namespace HHW.Budget

open Lower (Touch Valid)
open Lower.Pair

variable {w b c n d h k : Nat} {P Q : List Nat → Prop}

theorem CappedTree.weaken (t : CappedTree w b h P) (bc : b ≤ c) :
    CappedTree w c h P :=
  t.expand bc (Nat.le_refl _)

theorem CappedTree.lift (t : CappedTree w b h P) (hk : h ≤ k) :
    CappedTree w b k P := by
  induction t generalizing k with
  | leaf one => exact .leaf one
  | ask q width cost small _ _ ih₀ ih₁ =>
    cases k with
    | zero => omega
    | succ k => exact .ask q width cost small (ih₀ (by omega)) (ih₁ (by omega))

theorem Capped.weaken (s : Capped w b n d h) (bc : b ≤ c) : Capped w c n d h :=
  CappedTree.weaken s bc

theorem Capped.lift (s : Capped w b n d h) (hk : h ≤ k) : Capped w b n d k :=
  CappedTree.lift s hk

theorem Capped.down_n (s : Capped w b (n+1) d h) : Capped w b n d h := by
  apply CappedTree.mono s
  rintro X ⟨nd, sub, rest⟩
  refine ⟨nd, ?_, rest⟩
  intro i hi
  exact List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp (sub hi)))

namespace Capped

variable {a m : Nat} {q X : List Nat}

private theorem simulate {f : List Nat → List Nat} (t : CappedTree w m h Q)
    (inj : ∀ X Y, P X → P Y → (f X).Perm (f Y) → X.Perm Y)
    (pull : ∀ q, (∀ X, P X → Touch q (f X)) ∨
      (∃ p : List Nat, p.length = q.length ∧ ∀ X, P X → (Touch q (f X) ↔ Touch p X)))
    (good : ∀ X, P X → Q (f X)) : CappedTree w m h P := by
  suffices st : CappedTree w m h (fun X => P X ∧ Q (f X)) from
    st.mono (fun X hx => ⟨hx, good X hx⟩)
  clear good
  induction t with
  | leaf one =>
    exact .leaf (fun X Y hx hy => inj X Y hx.1 hy.1 (one _ _ hx.2 hy.2))
  | ask q width cost small _ _ no yes =>
    rcases pull q with constant | ⟨p, len, hp⟩
    · apply CappedTree.lift _ (Nat.le_succ _)
      apply CappedTree.weaken _ cost
      exact yes.mono (fun X hx => ⟨hx.1, hx.2, constant X hx.1⟩)
    · exact .ask p (by rwa [len]) cost (by rwa [len])
        (no.mono (fun X hx => ⟨hx.1.1, hx.1.2, mt (hp X hx.1.1).mp hx.2⟩))
        (yes.mono (fun X hx => ⟨hx.1.1, hx.1.2, (hp X hx.1.1).mpr hx.2⟩))

theorem simulate_a (t : CappedTree w m h Q) (good : ∀ X, P X → Q (a :: X)) :
    CappedTree w m h P := by
  refine simulate (f := (a :: ·)) t (fun _ _ _ _ e => e.cons_inv) ?_ good
  intro p
  by_cases hp : a ∈ p
  · exact .inl (fun _ _ => touch_cons.mpr (.inl hp))
  · exact .inr ⟨p, rfl, fun _ _ => by simp [touch_cons, hp]⟩

private theorem turn_pull (ax : a ∉ X) (bq : b ∉ q) :
    Touch q (turn a b X) ↔ Touch (q.map (fun i => if i = a then b else i)) X := by
  have aux : Touch q (turn a b X) ↔ (a ∈ q ∧ b ∈ X) ∨ Touch q X := by
    by_cases bx : b ∈ X <;> simp [turn, bx, touch_cons, bq]
  rw [aux]
  constructor
  · rintro (⟨aq, bx⟩ | ⟨j, jx, jq⟩)
    · exact ⟨b, bx, List.mem_map.mpr ⟨a, aq, if_pos rfl⟩⟩
    · have ne : j ≠ a := by rintro rfl; exact ax jx
      exact ⟨j, jx, List.mem_map.mpr ⟨j, jq, if_neg ne⟩⟩
  · rintro ⟨i, ix, mi⟩
    obtain ⟨j, jq, rfl⟩ := List.mem_map.mp mi
    split at ix
    · subst j
      exact .inl ⟨jq, ix⟩
    · exact .inr ⟨j, ix, jq⟩

private theorem simulate_b (t : CappedTree w m h Q) (hab : a ≠ b)
    (fresh : ∀ X, P X → a ∉ X) (good : ∀ X, P X → Q (turn a b X)) :
    CappedTree w m h P := by
  refine simulate (f := turn a b) t (fun X Y hx hy =>
    turn_perm hab (fresh X hx) (fresh Y hy)) ?_ good
  intro p
  by_cases hb : b ∈ p
  · exact .inl (fun _ _ => turn_hit hb)
  exact .inr ⟨_, List.length_map _, fun X hx => turn_pull (fresh X hx) hb⟩

theorem compress (hab : a ≠ b) (t : CappedTree w m h Q)
    (nd : ∀ X, P X → X.Nodup) (fresh : ∀ X, P X → a ∉ X)
    (closed : Closed b P) (left : ∀ X, P X → Q (a :: X))
    (right : ∀ X, P X → Q (turn a b X)) : CappedTree w m (h-1) P := by
  induction t generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => (one _ _ (left X hx) (left Y hy)).cons_inv)
  | @ask m c k Q q width cost small no yes ihno ihyes =>
    by_cases aq : a ∈ q
    · exact (simulate_a (a := a) yes
        (fun X hx => ⟨left X hx, touch_cons.mpr (.inl aq)⟩)).weaken cost
    by_cases bq : b ∈ q
    · exact (simulate_b yes hab fresh
        (fun X hx => ⟨right X hx, turn_hit bq⟩)).weaken cost
    cases k with
    | zero =>
      have all : ∀ X, P X → b ∈ X := fun X hx =>
        last_query hab aq bq (fresh X hx) no.forget.forget yes.forget.forget (left X hx) (right X hx)
      exact .leaf (fun _ _ => closed_unique closed nd all)
    | succ k =>
      refine .ask q width cost small ?_ ?_
      · exact ihno (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_no closed q)
          (fun X hx => ⟨left X hx.1, fun hit => (touch_cons.mp hit).elim aq hx.2⟩)
          (fun X hx => ⟨right X hx.1, mt (turn_outside aq bq).mp hx.2⟩)
      · exact ihyes (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_yes closed bq)
          (fun X hx => ⟨left X hx.1, touch_cons.mpr (.inr hx.2)⟩)
          (fun X hx => ⟨right X hx.1, (turn_outside aq bq).mpr hx.2⟩)

theorem compressLast (hd : d+1 < n+1) (lt : b < n)
    (s : CappedTree w m h (Valid (List.range (n+1)) (d+1) [[n,b]])) :
    ∃ k, h = k+1 ∧ Capped w m n d k := by
  have sub : List.range n ⊆ List.range (n+1) := fun _ hi =>
    List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hi))
  have fresh : ∀ X, Valid (List.range n) d [] X → n ∉ X :=
    fun _ hx nx => Nat.lt_irrefl _ (List.mem_range.mp (hx.2.1 nx))
  have left : ∀ X, Valid (List.range n) d [] X →
      Valid (List.range (n+1)) (d+1) [[n,b]] (n :: X) :=
    fun X hx => cons_valid hx (fresh X hx) sub (by simp) (.head _)
  have right : ∀ X, Valid (List.range n) d [] X → b ∉ X →
      Valid (List.range (n+1)) (d+1) [[n,b]] (b :: X) :=
    fun _ hx bx => cons_valid hx bx sub (sub (List.mem_range.mpr lt)) (.tail _ (.head _))
  obtain ⟨k,rfl,_⟩ := Contract.compressLast hd lt s.forget
  refine ⟨k, rfl, compress (by omega : n ≠ b) s (fun _ hx => hx.1) fresh
    (valid_closed (by simp)) left ?_⟩
  intro X hx
  by_cases bx : b ∈ X <;> simp only [turn, bx, if_true, if_false]
  · exact left X hx
  · exact right X hx bx

theorem compressFull (hd : d+1 < n+1) (s : Capped w b (n+1) (d+1) h) :
    ∃ k, h = k+1 ∧ Capped w b n d k := by
  apply compressLast hd (by omega : 0 < n)
  exact CappedTree.mono s (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, by simp⟩)

open Split (swap swap_twice touch_swap swap_valid into_smaller nodup_swap)
private theorem swapTree (a b : Nat) (t : CappedTree w m h P)
    (ok : ∀ X, Q X → P (X.map (swap a b))) : CappedTree w m h Q := by
  refine simulate (f := (·.map (swap a b))) t ?_ ?_ ok
  · intro X Y _ _ same
    simpa only [swap_twice] using same.map (swap a b)
  · exact fun _ => .inr ⟨_, List.length_map _, fun _ _ => touch_swap a b⟩

theorem negative (sub : q ⊆ List.range n) (nd : q.Nodup)
    (t : CappedTree w m h (fun X => Valid (List.range n) d [] X ∧ ¬ Touch q X)) :
    Capped w m (n-q.length) d h := by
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
    (t : CappedTree w m h (fun X => Valid (List.range (n+1)) (d+1) [] X ∧ Touch q X)) :
    ∃ k, h = k+1 ∧ Capped w m n d k := by
  match q with
  | [] => simp at len
  | [_] => simp at len
  | a :: b :: r =>
    have ha := sub (List.mem_cons_self ..)
    have hb := sub (List.Mem.tail _ (List.mem_cons_self ..))
    have ne : b ≠ a := by
      rintro rfl
      exact (List.nodup_cons.mp nd).1 (List.mem_cons_self ..)
    apply compressLast hd (List.mem_range.mp (into_smaller ha hb ne))
    apply swapTree a n t
    rintro X ⟨nx, sx, lx, ps⟩
    refine ⟨swap_valid ha nx sx lx, ?_⟩
    rw [touch_swap, List.map_cons, List.map_cons]
    obtain ⟨i, ix, iq⟩ := ps _ (List.mem_cons_self ..)
    refine ⟨i, ix, ?_⟩
    rw [show swap a n a = n by simp [swap]]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at iq ⊢
    exact iq.imp_right Or.inl

/-- Both the effective first-query size and the residual budget are retained. -/
theorem first (hd : d+1 < n+1) (s : Capped w b (n+1) (d+1) (h+1)) :
    ∃ c q, q ≤ w ∧ c ≤ b ∧ (q ≤ 2 ∨ c < b) ∧ Capped w c (n+1-q) (d+1) h ∧
      (2 ≤ q → ∃ k, h = k+1 ∧ Capped w c n d k) := by
  cases s with
  | leaf one =>
    obtain ⟨_, hk, _⟩ := compressFull hd (.leaf one : CappedTree w b 0 _)
    omega
  | @ask _ c _ _ p width cost small no yes =>
    let q := (List.range (n+1)).filter (fun i => i ∈ p)
    have sub : q ⊆ List.range (n+1) := (List.filter_sublist ..).subset
    have nd : q.Nodup := List.nodup_range.sublist (List.filter_sublist ..)
    have qp : q ⊆ p := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
    have len := nd.length_le_of_subset qp
    refine ⟨c, q.length, Nat.le_trans len width, cost, small.imp_left (Nat.le_trans len ·), ?_, ?_⟩
    · apply negative sub nd
      apply no.mono
      rintro X ⟨hx, miss⟩
      refine ⟨hx, ?_⟩
      rintro ⟨i, ix, ip⟩
      exact miss ⟨i, ix, List.mem_filter.mpr ⟨hx.2.1 ix, decide_eq_true ip⟩⟩
    · intro big
      apply positive hd sub nd big
      apply yes.mono
      rintro X ⟨hx, i, ix, iq⟩
      exact ⟨hx, i, ix, qp iq⟩

end Capped
end HHW.Budget
