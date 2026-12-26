import Budget.Base

/-!
# Preserving the large-test budget under pair compression

The two possible realizations at a contracted pair are those of
`Lower.Pair`. In the second realization an occurrence of the erased item
in a later test is replaced by the surviving item. This avoids increasing
the length of a two-item query. Queries with a forced answer are skipped.
-/

namespace HHW.Budget

open Lower (Touch Valid)
open Lower.Pair

namespace Contract

variable {a b d h m : Nat} {P Q : List Nat → Prop} {q X : List Nat}

private theorem simulate {f : List Nat → List Nat} (t : Tree m h Q)
    (inj : ∀ X Y, P X → P Y → (f X).Perm (f Y) → X.Perm Y)
    (pull : ∀ q, (∀ X, P X → Touch q (f X)) ∨
      (∃ p : List Nat, p.length = q.length ∧ ∀ X, P X → (Touch q (f X) ↔ Touch p X)))
    (good : ∀ X, P X → Q (f X)) : Tree m h P := by
  suffices st : Tree m h (fun X => P X ∧ Q (f X)) from
    st.mono (fun X hx => ⟨hx, good X hx⟩)
  clear good
  induction t with
  | leaf one =>
    exact .leaf (fun X Y hx hy => inj X Y hx.1 hy.1 (one _ _ hx.2 hy.2))
  | ask q cost small _ _ no yes =>
    rcases pull q with constant | ⟨p, len, hp⟩
    · apply Tree.lift _ (Nat.le_succ _)
      apply Tree.weaken _ cost
      exact yes.mono (fun X hx => ⟨hx.1, hx.2, constant X hx.1⟩)
    · exact .ask p cost (by rwa [len])
        (no.mono (fun X hx => ⟨hx.1.1, hx.1.2, mt (hp X hx.1.1).mp hx.2⟩))
        (yes.mono (fun X hx => ⟨hx.1.1, hx.1.2, (hp X hx.1.1).mpr hx.2⟩))

theorem simulate_a (t : Tree m h Q) (good : ∀ X, P X → Q (a :: X)) :
    Tree m h P := by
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

private theorem simulate_b (t : Tree m h Q) (hab : a ≠ b)
    (fresh : ∀ X, P X → a ∉ X) (good : ∀ X, P X → Q (turn a b X)) :
    Tree m h P := by
  refine simulate (f := turn a b) t (fun X Y hx hy =>
    turn_perm hab (fresh X hx) (fresh Y hy)) ?_ good
  intro p
  by_cases hb : b ∈ p
  · exact .inl (fun _ _ => turn_hit hb)
  exact .inr ⟨_, List.length_map _, fun X hx => turn_pull (fresh X hx) hb⟩

theorem compress (hab : a ≠ b) (t : Tree m h Q)
    (nd : ∀ X, P X → X.Nodup) (fresh : ∀ X, P X → a ∉ X)
    (closed : Closed b P) (left : ∀ X, P X → Q (a :: X))
    (right : ∀ X, P X → Q (turn a b X)) : Tree m (h-1) P := by
  induction t generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => (one _ _ (left X hx) (left Y hy)).cons_inv)
  | @ask m c k Q q cost small no yes ihno ihyes =>
    by_cases aq : a ∈ q
    · exact (simulate_a (a := a) yes
        (fun X hx => ⟨left X hx, touch_cons.mpr (.inl aq)⟩)).weaken cost
    by_cases bq : b ∈ q
    · exact (simulate_b yes hab fresh
        (fun X hx => ⟨right X hx, turn_hit bq⟩)).weaken cost
    cases k with
    | zero =>
      have all : ∀ X, P X → b ∈ X := fun X hx =>
        last_query hab aq bq (fresh X hx) no.forget yes.forget (left X hx) (right X hx)
      exact .leaf (fun _ _ => closed_unique closed nd all)
    | succ k =>
      refine .ask q cost small ?_ ?_
      · exact ihno (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_no closed q)
          (fun X hx => ⟨left X hx.1, fun hit => (touch_cons.mp hit).elim aq hx.2⟩)
          (fun X hx => ⟨right X hx.1, mt (turn_outside aq bq).mp hx.2⟩)
      · exact ihyes (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_yes closed bq)
          (fun X hx => ⟨left X hx.1, touch_cons.mpr (.inr hx.2)⟩)
          (fun X hx => ⟨right X hx.1, (turn_outside aq bq).mpr hx.2⟩)

theorem compressLast {n : Nat} (hd : d+1 < n+1) (lt : b < n)
    (s : Solve m h (List.range (n+1)) (d+1) [[n,b]]) :
    ∃ k, h = k+1 ∧ Solvable m n d k := by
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
  cases h with
  | zero =>
    let X := ((List.range n).erase b).take d
    have bx : b ∉ X := fun mem =>
      List.nodup_range.not_mem_erase (List.take_subset _ _ mem)
    have hx : Valid (List.range n) d [] X := by
      refine ⟨(List.nodup_range.erase b).sublist (List.take_sublist ..),
        (List.take_subset _ _).trans List.erase_subset, ?_, by simp⟩
      rw [show X = _ from rfl, List.length_take, List.length_erase_of_mem (List.mem_range.mpr lt),
        List.length_range, Nat.min_eq_left (by omega)]
    have same := zero_unique (Tree.forget s) (left _ hx) (right _ hx bx)
    have nm := List.mem_cons.mp (same.subset List.mem_cons_self)
    exact False.elim ((fresh X hx) (nm.resolve_left (by omega)))
  | succ k =>
    refine ⟨k, rfl, compress (by omega : n ≠ b) s (fun _ hx => hx.1) fresh
      (valid_closed (by simp)) left ?_⟩
    intro X hx
    by_cases bx : b ∈ X <;> simp only [turn, bx, if_true, if_false]
    · exact left X hx
    · exact right X hx bx

end Contract

theorem compressFull {b n d h : Nat} (hd : d+1 < n+1) (s : Solvable b (n+1) (d+1) h) :
    ∃ k, h = k+1 ∧ Solvable b n d k := by
  apply Contract.compressLast hd (by omega : 0 < n)
  exact Tree.mono s (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, by simp⟩)

end HHW.Budget
