import Budget.Joint
import Budget.CapStep

/-!
# Joint bounds under contraction

When a query becomes constant its two allowances can be relaxed to the
parent's allowances. Other pullbacks preserve the size of the query and
the sign of its outcome. A positive branch now spends both allowances.
-/

namespace HHW.Budget

open Lower (Touch Valid)
open Lower.Pair

variable {w b c n d h k z r : Nat} {P Q : List Nat → Prop}

theorem JointTree.weaken (t : JointTree w b z h P) (bc : b ≤ c) (zr : z ≤ r) :
    JointTree w c r h P :=
  t.expand bc zr (Nat.le_refl _)

theorem JointTree.lift (t : JointTree w b z h P) (hk : h ≤ k) :
    JointTree w b z k P := by
  induction t generalizing k with
  | leaf one => exact .leaf one
  | ask q width cost positive small _ _ ih₀ ih₁ =>
    cases k with
    | zero => omega
    | succ k => exact .ask q width cost positive small (ih₀ (by omega)) (ih₁ (by omega))

theorem Joint.weaken (s : Joint w b z n d h) (bc : b ≤ c) (zr : z ≤ r) :
    Joint w c r n d h :=
  JointTree.weaken s bc zr

theorem Joint.lift (s : Joint w b z n d h) (hk : h ≤ k) : Joint w b z n d k :=
  JointTree.lift s hk

theorem Joint.toCapped (s : Joint w b z n d h) : Capped w b n d h :=
  JointTree.toCapped s

theorem Joint.ofCapped (s : Capped w b n d h) (le : b ≤ z) : Joint w b z n d h :=
  JointTree.ofCapped s le

theorem Joint.down_n (s : Joint w b z (n+1) d h) : Joint w b z n d h := by
  apply JointTree.mono s
  rintro X ⟨nd, sub, rest⟩
  refine ⟨nd, ?_, rest⟩
  intro i hi
  exact List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp (sub hi)))

namespace Joint

variable {a m : Nat} {q X : List Nat}

private theorem simulate {f : List Nat → List Nat} (t : JointTree w m z h Q)
    (inj : ∀ X Y, P X → P Y → (f X).Perm (f Y) → X.Perm Y)
    (pull : ∀ q, (∀ X, P X → Touch q (f X)) ∨
      (∃ p : List Nat, p.length = q.length ∧ ∀ X, P X → (Touch q (f X) ↔ Touch p X)))
    (good : ∀ X, P X → Q (f X)) : JointTree w m z h P := by
  suffices st : JointTree w m z h (fun X => P X ∧ Q (f X)) from
    st.mono (fun X hx => ⟨hx, good X hx⟩)
  clear good
  induction t with
  | leaf one =>
    exact .leaf (fun X Y hx hy => inj X Y hx.1 hy.1 (one _ _ hx.2 hy.2))
  | ask q width cost pos small _ _ no yes =>
    rcases pull q with constant | ⟨p, len, hp⟩
    · apply JointTree.lift _ (Nat.le_succ _)
      apply JointTree.weaken _ cost pos
      exact yes.mono (fun X hx => ⟨hx.1, hx.2, constant X hx.1⟩)
    · exact .ask p (by rwa [len]) cost pos (by rwa [len])
        (no.mono (fun X hx => ⟨hx.1.1, hx.1.2, mt (hp X hx.1.1).mp hx.2⟩))
        (yes.mono (fun X hx => ⟨hx.1.1, hx.1.2, (hp X hx.1.1).mpr hx.2⟩))

theorem simulate_a (t : JointTree w m z h Q) (good : ∀ X, P X → Q (a :: X)) :
    JointTree w m z h P := by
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

private theorem simulate_b (t : JointTree w m z h Q) (hab : a ≠ b)
    (fresh : ∀ X, P X → a ∉ X) (good : ∀ X, P X → Q (turn a b X)) :
    JointTree w m z h P := by
  refine simulate (f := turn a b) t (fun X Y hx hy =>
    turn_perm hab (fresh X hx) (fresh Y hy)) ?_ good
  intro p
  by_cases hb : b ∈ p
  · exact .inl (fun _ _ => turn_hit hb)
  exact .inr ⟨_, List.length_map _, fun X hx => turn_pull (fresh X hx) hb⟩

theorem compress (hab : a ≠ b) (t : JointTree w m z h Q)
    (nd : ∀ X, P X → X.Nodup) (fresh : ∀ X, P X → a ∉ X)
    (closed : Closed b P) (left : ∀ X, P X → Q (a :: X))
    (right : ∀ X, P X → Q (turn a b X)) : JointTree w m z (h-1) P := by
  induction t generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => (one _ _ (left X hx) (left Y hy)).cons_inv)
  | @ask m z c r k Q q width cost pos small no yes ihno ihyes =>
    by_cases aq : a ∈ q
    · exact (simulate_a (a := a) yes
        (fun X hx => ⟨left X hx, touch_cons.mpr (.inl aq)⟩)).weaken cost pos
    by_cases bq : b ∈ q
    · exact (simulate_b yes hab fresh
        (fun X hx => ⟨right X hx, turn_hit bq⟩)).weaken cost pos
    cases k with
    | zero =>
      have all : ∀ X, P X → b ∈ X := fun X hx =>
        last_query hab aq bq (fresh X hx) no.toCapped.forget.forget yes.toCapped.forget.forget
          (left X hx) (right X hx)
      exact .leaf (fun _ _ => closed_unique closed nd all)
    | succ k =>
      refine .ask q width cost pos small ?_ ?_
      · exact ihno (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_no closed q)
          (fun X hx => ⟨left X hx.1, fun hit => (touch_cons.mp hit).elim aq hx.2⟩)
          (fun X hx => ⟨right X hx.1, mt (turn_outside aq bq).mp hx.2⟩)
      · exact ihyes (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_yes closed bq)
          (fun X hx => ⟨left X hx.1, touch_cons.mpr (.inr hx.2)⟩)
          (fun X hx => ⟨right X hx.1, (turn_outside aq bq).mpr hx.2⟩)

theorem compressLast (hd : d+1 < n+1) (lt : b < n)
    (s : JointTree w m z h (Valid (List.range (n+1)) (d+1) [[n,b]])) :
    ∃ k, h = k+1 ∧ Joint w m z n d k := by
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
  obtain ⟨k,rfl,_⟩ := Capped.compressLast hd lt s.toCapped
  refine ⟨k, rfl, compress (by omega : n ≠ b) s (fun _ hx => hx.1) fresh
    (valid_closed (by simp)) left ?_⟩
  intro X hx
  by_cases bx : b ∈ X <;> simp only [turn, bx, if_true, if_false]
  · exact left X hx
  · exact right X hx bx

theorem compressFull (hd : d+1 < n+1) (s : Joint w b z (n+1) (d+1) h) :
    ∃ k, h = k+1 ∧ Joint w b z n d k := by
  apply compressLast hd (by omega : 0 < n)
  exact JointTree.mono s (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, by simp⟩)

open Split (swap swap_twice touch_swap swap_valid into_smaller nodup_swap)
private theorem swapTree (a b : Nat) (t : JointTree w m z h P)
    (ok : ∀ X, Q X → P (X.map (swap a b))) : JointTree w m z h Q := by
  refine simulate (f := (·.map (swap a b))) t ?_ ?_ ok
  · intro X Y _ _ same
    simpa only [swap_twice] using same.map (swap a b)
  · exact fun _ => .inr ⟨_, List.length_map _, fun _ _ => touch_swap a b⟩

theorem negative (sub : q ⊆ List.range n) (nd : q.Nodup)
    (t : JointTree w m z h (fun X => Valid (List.range n) d [] X ∧ ¬ Touch q X)) :
    Joint w m z (n-q.length) d h := by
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
    (t : JointTree w m z h (fun X => Valid (List.range (n+1)) (d+1) [] X ∧ Touch q X)) :
    ∃ k, h = k+1 ∧ Joint w m z n d k := by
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

/-- A first question of effective size at least two admits a contraction.
A smaller one admits a one-item reduction on its negative branch. -/
theorem first (hd : d+1 < n+1) (s : Joint w b z (n+1) (d+1) (h+1)) :
    Joint w b z n (d+1) h ∨ ∃ k, h = k+1 ∧ Joint w b z n d k := by
  cases s with
  | leaf one =>
    obtain ⟨_, hk, _⟩ := compressFull hd (.leaf one : JointTree w b z 0 _)
    omega
  | ask p _ cost pos _ no yes =>
    let q := (List.range (n+1)).filter (fun i => i ∈ p)
    have sub : q ⊆ List.range (n+1) := (List.filter_sublist ..).subset
    have nd : q.Nodup := List.nodup_range.sublist (List.filter_sublist ..)
    have qp : q ⊆ p := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
    by_cases big : 2 ≤ q.length
    · right
      apply positive hd sub nd big
      apply (yes.weaken cost pos).mono
      rintro X ⟨hx, i, ix, iq⟩
      exact ⟨hx, i, ix, qp iq⟩
    · left
      have smaller : Joint w b z (n+1-q.length) (d+1) h := by
        apply negative sub nd
        apply (no.weaken cost (Nat.le_refl _)).mono
        rintro X ⟨hx, miss⟩
        refine ⟨hx, ?_⟩
        rintro ⟨i, ix, ip⟩
        exact miss ⟨i, ix, List.mem_filter.mpr ⟨hx.2.1 ix, decide_eq_true ip⟩⟩
      rcases (by omega : q.length = 0 ∨ q.length = 1) with e | e <;> rw [e] at smaller
      · exact smaller.down_n
      · exact smaller

end Joint
end HHW.Budget
