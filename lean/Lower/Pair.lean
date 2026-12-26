import Lower.Base

namespace HHW.Lower

namespace Pair

variable {a b d h : Nat} {U X Y q : List Nat} {R : List (List Nat)}
  {P Q : List Nat → Prop}

/-- The realization with b certainly defective. When b belongs to the
    compressed input, both real items are defective. -/
def turn (a b : Nat) (X : List Nat) : List Nat :=
  (if b ∈ X then a else b) :: X

theorem turn_perm (hab : a ≠ b) (hX : a ∉ X) (hY : a ∉ Y)
    (e : (turn a b X).Perm (turn a b Y)) : X.Perm Y := by
  by_cases bx : b ∈ X <;> by_cases by' : b ∈ Y
  · simp only [turn, if_pos bx, if_pos by'] at e
    exact e.cons_inv
  · have ea := (e.mem_iff (a := a)).mp (by simp [turn, bx])
    simp [turn, by', hab, hY] at ea
  · have ea := (e.mem_iff (a := a)).mpr (by simp [turn, by'])
    simp [turn, bx, hab, hX] at ea
  · simp only [turn, if_neg bx, if_neg by'] at e
    exact e.cons_inv

private theorem split_mem (m : a ∈ X) : ∃ t, X.Perm (a :: t) := by
  induction X with
  | nil => cases m
  | cons i x ih =>
    rcases List.mem_cons.mp m with rfl | m'
    · exact ⟨x, .refl _⟩
    · obtain ⟨t, ht⟩ := ih m'
      exact ⟨i :: t, (ht.cons i).trans (.swap _ _ _)⟩

private theorem perm_ext (nx : X.Nodup) (ny : Y.Nodup)
    (iff : ∀ i, i ∈ X ↔ i ∈ Y) : X.Perm Y := by
  induction X generalizing Y with
  | nil =>
    cases Y with
    | nil => exact .nil
    | cons j y => exact False.elim (List.not_mem_nil ((iff j).mpr (.head _)))
  | cons i x ih =>
    obtain ⟨t, ht⟩ := split_mem ((iff i).mp (.head _))
    obtain ⟨ix, ndx⟩ := List.nodup_cons.mp nx
    obtain ⟨it, ndt⟩ := List.nodup_cons.mp (ny.perm ht)
    refine (List.Perm.cons i (ih ndx ndt ?_)).trans ht.symm
    intro j
    by_cases e : j = i
    · simp [e, ix, it]
    · simpa [e] using (iff j).trans ht.mem_iff

/-- Replace b by an external item drawn from any other feasible input.
    This property survives every test avoiding the pair. -/
def Closed (b : Nat) (P : List Nat → Prop) : Prop :=
  ∀ X Y T j, P X → P Y → X.Perm (b :: T) → j ∈ Y → j ∉ X → P (j :: T)

theorem closed_unique (closed : Closed b P)
    (nd : ∀ X, P X → X.Nodup)
    (all : ∀ X, P X → b ∈ X) (hx : P X) (hy : P Y) : X.Perm Y := by
  have sub : ∀ X Y, P X → P Y → Y ⊆ X := by
    intro x y px py j jy
    by_cases jx : j ∈ x
    · exact jx
    exfalso
    obtain ⟨t, ht⟩ := split_mem (all x px)
    have ej := all _ (closed x y t j px py ht jy jx)
    rcases List.mem_cons.mp ej with beq | bad
    · exact jx (beq ▸ (all x px))
    · exact (List.nodup_cons.mp ((nd x px).perm ht)).1 bad
  exact perm_ext (nd X hx) (nd Y hy)
    (fun _ => ⟨fun m => sub Y X hy hx m, fun m => sub X Y hx hy m⟩)

theorem touch_cons : Touch q (a :: X) ↔ a ∈ q ∨ Touch q X := by
  constructor
  · rintro ⟨j, hj, hq⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact .inl hq
    · exact .inr ⟨j, hj', hq⟩
  · rintro (ha | ⟨j, hj, hq⟩)
    · exact ⟨a, .head _, ha⟩
    · exact ⟨j, .tail _ hj, hq⟩

theorem cons_touch : Touch (a :: q) X ↔ a ∈ X ∨ Touch q X := by
  constructor
  · rintro ⟨j, hj, hq⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact .inl hj
    · exact .inr ⟨j, hj, hq'⟩
  · rintro (ha | ⟨j, hj, hq⟩)
    · exact ⟨a, ha, .head _⟩
    · exact ⟨j, hj, .tail _ hq⟩

theorem turn_hit (hb : b ∈ q) : Touch q (turn a b X) := by
  refine ⟨b, ?_, hb⟩
  by_cases bx : b ∈ X <;> simp [turn, bx]

theorem turn_outside (ha : a ∉ q) (hb : b ∉ q) :
    Touch q (turn a b X) ↔ Touch q X := by
  by_cases bx : b ∈ X <;> simp [turn, bx, touch_cons, ha, hb]

/-- Simulating a fixed realization. A query may also have a forced
    positive answer, in which case a redundant split preserves the budget. -/
theorem simulate {f : List Nat → List Nat} (t : Tree h Q)
    (inj : ∀ X Y, P X → P Y → (f X).Perm (f Y) → X.Perm Y)
    (pull : ∀ q, (∀ X, Touch q (f X)) ∨ (∃ p, ∀ X, Touch q (f X) ↔ Touch p X))
    (good : ∀ X, P X → Q (f X)) : Tree h P := by
  suffices st : Tree h (fun X => P X ∧ Q (f X)) from
    st.mono (fun X hx => ⟨hx, good X hx⟩)
  clear good
  induction t with
  | leaf one =>
    exact .leaf (fun X Y hx hy => inj X Y hx.1 hy.1 (one _ _ hx.2 hy.2))
  | ask q _ _ no yes =>
    rcases pull q with constant | ⟨p, hp⟩
    · exact .ask [] (yes.mono (fun X hx => ⟨hx.1.1, hx.1.2, constant X⟩))
        (yes.mono (fun X hx => ⟨hx.1.1, hx.1.2, constant X⟩))
    · exact .ask p (no.mono (fun X hx => ⟨hx.1.1, hx.1.2, mt (hp X).mp hx.2⟩))
        (yes.mono (fun X hx => ⟨hx.1.1, hx.1.2, (hp X).mpr hx.2⟩))

theorem simulate_a (t : Tree h Q) (good : ∀ X, P X → Q (a :: X)) : Tree h P := by
  refine simulate (f := (a :: ·)) t (fun _ _ _ _ e => e.cons_inv) ?_ good
  intro p
  by_cases hp : a ∈ p
  · exact .inl (fun X => touch_cons.mpr (.inl hp))
  · exact .inr ⟨p, fun X => by simp [touch_cons, hp]⟩

theorem simulate_b (t : Tree h Q) (hab : a ≠ b) (fresh : ∀ X, P X → a ∉ X)
    (good : ∀ X, P X → Q (turn a b X)) : Tree h P := by
  refine simulate (f := turn a b) t (fun X Y hx hy =>
    turn_perm hab (fresh X hx) (fresh Y hy)) ?_ good
  intro p
  by_cases hb : b ∈ p
  · exact .inl (fun _ => turn_hit hb)
  by_cases ha : a ∈ p
  · refine .inr ⟨b :: p, fun X => ?_⟩
    by_cases bx : b ∈ X <;> simp [turn, bx, touch_cons, cons_touch, ha, hb]
  · exact .inr ⟨p, fun _ => turn_outside ha hb⟩

theorem touch_replace {T : List Nat} (h : b ∉ q) (hit : Touch q X)
    (e : X.Perm (b :: T)) (j : Nat) : Touch q (j :: T) := by
  rcases hit with ⟨i, ix, iq⟩
  rcases List.mem_cons.mp (e.subset ix) with rfl | it
  · exact False.elim (h iq)
  · exact ⟨i, .tail _ it, iq⟩

theorem closed_no (closed : Closed b P) (q : List Nat) :
    Closed b (fun X => P X ∧ ¬ Touch q X) := by
  intro x y t j hx hy ep jy jx
  refine ⟨closed x y t j hx.1 hy.1 ep jy jx, ?_⟩
  rintro ⟨i, iz, iq⟩
  rcases List.mem_cons.mp iz with rfl | im
  · exact hy.2 ⟨_, jy, iq⟩
  · exact hx.2 ⟨i, ep.symm.subset (.tail _ im), iq⟩

theorem closed_yes (closed : Closed b P) (hb : b ∉ q) :
    Closed b (fun X => P X ∧ Touch q X) :=
  fun x y t j hx hy ep jy jx =>
    ⟨closed x y t j hx.1 hy.1 ep jy jx, touch_replace hb hx.2 ep j⟩

theorem zero_unique (t : Tree 0 Q) (hx : Q X) (hy : Q Y) : X.Perm Y := by
  cases t with | leaf one => exact one _ _ hx hy

/-- If only one outside test remains, the two realizations of each
    compressed input end at the same leaf. Thus both items are defective
    in every remaining candidate. -/
theorem last_query (hab : a ≠ b) (ha : a ∉ q) (hb : b ∉ q) (ax : a ∉ X)
    (no : Tree 0 (fun X => Q X ∧ ¬ Touch q X))
    (yes : Tree 0 (fun X => Q X ∧ Touch q X)) (left : Q (a :: X))
    (right : Q (turn a b X)) : b ∈ X := by
  have same : (a :: X).Perm (turn a b X) := by
    letI : Decidable (Touch q X) :=
      decidable_of_iff (X.any (fun i => i ∈ q) = true) (by simp [Touch, List.any_eq_true])
    by_cases t : Touch q X
    · exact zero_unique yes ⟨left, touch_cons.mpr (.inr t)⟩
        ⟨right, (turn_outside ha hb).mpr t⟩
    · exact zero_unique no ⟨left, by simp [touch_cons, ha, t]⟩
        ⟨right, mt (turn_outside ha hb).mp t⟩
  have ea := same.subset (List.mem_cons_self (a := a) (l := X))
  by_cases bx : b ∈ X
  · exact bx
  · simp [turn, bx, hab, ax] at ea

/-- A first query meeting the pair can be answered for free. Before that
    query the two possible realizations remain available. -/
theorem compress (hab : a ≠ b) (t : Tree h Q)
    (nd : ∀ X, P X → X.Nodup) (fresh : ∀ X, P X → a ∉ X)
    (closed : Closed b P) (left : ∀ X, P X → Q (a :: X))
    (right : ∀ X, P X → Q (turn a b X)) : Tree (h-1) P := by
  induction t generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => (one _ _ (left X hx) (left Y hy)).cons_inv)
  | @ask k Q q no yes ihno ihyes =>
    by_cases aq : a ∈ q
    · exact simulate_a (a := a) yes (fun X hx => ⟨left X hx, touch_cons.mpr (.inl aq)⟩)
    by_cases bq : b ∈ q
    · exact simulate_b yes hab fresh (fun X hx => ⟨right X hx, turn_hit bq⟩)
    cases k with
    | zero =>
      have all : ∀ X, P X → b ∈ X := fun X hx =>
        last_query hab aq bq (fresh X hx) no yes (left X hx) (right X hx)
      exact .leaf (fun _ _ => closed_unique closed nd all)
    | succ k =>
      refine .ask q ?_ ?_
      · exact ihno (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_no closed q)
          (fun X hx => ⟨left X hx.1, fun hit => (touch_cons.mp hit).elim aq hx.2⟩)
          (fun X hx => ⟨right X hx.1, mt (turn_outside aq bq).mp hx.2⟩)
      · exact ihyes (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_yes closed bq)
          (fun X hx => ⟨left X hx.1, touch_cons.mpr (.inr hx.2)⟩)
          (fun X hx => ⟨right X hx.1, (turn_outside aq bq).mpr hx.2⟩)

theorem valid_closed (hb : ∀ q ∈ R, b ∉ q) :
    Closed b (Valid U d R) := by
  intro x y t j hx hy ep jy jx
  have sub : t ⊆ x := fun _ m => ep.symm.subset (.tail _ m)
  refine ⟨List.nodup_cons.mpr ⟨fun m => jx (sub m), (List.nodup_cons.mp (hx.1.perm ep)).2⟩,
    ?_, ?_, fun p hp => touch_replace (hb p hp) (hx.2.2.2 p hp) ep j⟩
  · intro i iz
    rcases List.mem_cons.mp iz with rfl | m
    · exact hy.2.1 jy
    · exact hx.2.1 (sub m)
  · exact ep.length_eq.symm.trans hx.2.2.1

theorem cons_valid (hx : Valid U d R X) (ax : a ∉ X)
    {V p : List Nat} (sub : U ⊆ V) (av : a ∈ V) (ap : a ∈ p) :
    Valid V (d+1) (p :: R) (a :: X) := by
  refine ⟨List.nodup_cons.mpr ⟨ax, hx.1⟩, ?_, by simp [hx.2.2.1], ?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact av
    · exact sub (hx.2.1 m)
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | m
    · exact touch_cons.mpr (.inl ap)
    · exact touch_cons.mpr (.inr (hx.2.2.2 q m))

end Pair

variable {a b d h : Nat} {U : List Nat} {R : List (List Nat)}

/-- The known defective singleton can be fixed throughout a strategy. -/
theorem single_compress (ha : a ∉ U)
    (s : Solve h (a :: U) (d+1) ([a] :: R)) : Solve h U d R := by
  refine Pair.simulate_a (a := a) s ?_
  intro X hx
  exact Pair.cons_valid hx (fun m => ha (hx.2.1 m)) (fun _ m => .tail _ m)
    (.head _) (.head _)

/-- Contract an isolated positive pair using one fewer test. The surviving
    label b represents the case in which both real items are defective. -/
theorem pair_compress (hab : a ≠ b) (ha : a ∉ U) (hb : ∀ q ∈ R, b ∉ q)
    (s : Solve (h+1) (a :: b :: U) (d+1) ([a,b] :: R)) :
    Solve h (b :: U) d R := by
  have fresh : ∀ X, Valid (b :: U) d R X → a ∉ X := by
    intro X hx m
    exact (List.mem_cons.mp (hx.2.1 m)).elim hab ha
  have left : ∀ X, Valid (b :: U) d R X →
      Valid (a :: b :: U) (d+1) ([a,b] :: R) (a :: X) :=
    fun X hx => Pair.cons_valid hx (fresh X hx) (fun _ m => .tail _ m)
      (.head _) (.head _)
  refine Pair.compress hab s (fun X hx => hx.1) fresh (Pair.valid_closed hb) left ?_
  intro X hx
  by_cases bx : b ∈ X
  · simpa [Pair.turn, bx] using left X hx
  · simp only [Pair.turn, if_neg bx]
    exact Pair.cons_valid hx bx (fun _ m => .tail _ m)
      (.tail _ (.head _)) (.tail _ (.head _))

end HHW.Lower
