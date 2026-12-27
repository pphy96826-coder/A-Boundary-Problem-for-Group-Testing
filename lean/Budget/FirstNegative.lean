import Budget.CapLower
import Budget.SamePath

/-!
# Ordered allowances indexed by the number of subsequent positives

A large positive always costs two. At an even allowance 2b, a large
negative costs one when fee b is true. At an odd allowance it costs zero.
The same compression and growth results hold for every choice of fee.
-/

namespace HHW.Budget.FirstNegative

variable {fee : Nat → Bool}

open HHW.Lower (Valid Touch)

inductive CountTree (fee : Nat → Bool) (w : Nat) : Nat → Nat → (List Nat → Prop) → Prop where
  | leaf {k h : Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y) : CountTree fee w k h P
  | ask {k c j h : Nat} {P : List Nat → Prop} (q : List Nat)
      (width : q.length ≤ w) (residual : j ≤ k) (cost : c ≤ k)
      (small : q.length ≤ 2 ∨ c+2 ≤ k ∧ (k%2 = 1 ∨ fee (k/2) = false ∨ j < k))
      (no : CountTree fee w j h (fun X => P X ∧ ¬ Touch q X))
      (yes : CountTree fee w c h (fun X => P X ∧ Touch q X)) :
      CountTree fee w k (h+1) P

/-- Distinguish the exact layer under a width cap and ordered allowance. -/
def Metered (fee : Nat → Bool) (w k n d h : Nat) : Prop :=
  CountTree fee w k h (Valid (List.range n) d [])

variable {w k n d h a : Nat} {P Q : List Nat → Prop}

theorem CountTree.forget (t : CountTree fee w k h P) : Budget.Tree h h P := by
  induction t with
  | leaf one => exact .leaf one
  | ask q _ _ _ _ _ _ no yes =>
    exact .ask q (Nat.le_succ _) (.inr (Nat.lt_succ_self _)) no yes

theorem Metered.forget (s : Metered fee w k n d h) : Budget.Solvable h n d h :=
  CountTree.forget s

theorem CountTree.mono (t : CountTree fee w k h P) (sub : ∀ X, Q X → P X) :
    CountTree fee w k h Q := by
  induction t generalizing Q with
  | leaf one => exact .leaf (fun X Y hx hy => one X Y (sub X hx) (sub Y hy))
  | ask q width residual cost small _ _ no yes =>
    exact .ask q width residual cost small (no (fun X hx => ⟨sub X hx.1,hx.2⟩))
      (yes (fun X hx => ⟨sub X hx.1,hx.2⟩))

theorem CountTree.expand {v b : Nat} (t : CountTree fee w k h P) (budget : k ≤ b)
    (width : w ≤ v) : CountTree fee v b h P := by
  induction t generalizing b with
  | leaf one => exact .leaf one
  | @ask k c j h P q size residual cost small _ _ no yes =>
    exact .ask q (Nat.le_trans size width) (Nat.le_trans residual budget)
      (Nat.le_trans cost budget) (small.imp_right (by
        by_cases e : k = b
        · subst b; exact id
        · omega))
      (no (Nat.le_refl _)) (yes (Nat.le_refl _))

theorem CountTree.pair_only (hw : 2 ≤ w) (t : Budget.Tree 0 h P) : CountTree fee w k h P := by
  generalize zero : 0 = b at t
  induction t with
  | leaf one => exact .leaf one
  | @ask b c h P q cost small _ _ no yes =>
    have le : q.length ≤ 2 := small.resolve_right (by omega)
    exact .ask q (Nat.le_trans le hw) (Nat.le_refl _) (Nat.le_refl _) (.inl le)
      (no (by omega)) (yes (by omega))

private theorem erasing {X : List Nat} (nd : X.Nodup) (q : List Nat) :
    Touch (q.filter (· != a)) X ↔ Touch q (X.erase a) := by
  constructor
  · rintro ⟨i,ix,iq⟩
    obtain ⟨mem,ne⟩ := List.mem_filter.mp iq
    exact ⟨i,nd.mem_erase_iff.mpr ⟨bne_iff_ne.mp ne,ix⟩,mem⟩
  · rintro ⟨i,ix,iq⟩
    obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp ix
    exact ⟨i,mem,List.mem_filter.mpr ⟨iq,bne_iff_ne.mpr ne⟩⟩

/-- Removing charges cannot invalidate an existing tree. -/
theorem CountTree.discount {other : Nat → Bool} (t : CountTree fee w k h P)
    (less : ∀ i, other i = true → fee i = true) : CountTree other w k h P := by
  induction t with
  | leaf one => exact .leaf one
  | @ask k c j h P q size residual cost small _ _ no yes =>
    refine .ask q size residual cost ?_ no yes
    rcases small with s | ⟨value, odd | off | paid⟩
    · exact .inl s
    · exact .inr ⟨value, .inl odd⟩
    · have clear : other (k/2) = false := by
        cases eq : other (k/2) with
        | false => rfl
        | true => have := less _ eq; simp [off] at this
      exact .inr ⟨value, .inr (.inl clear)⟩
    · exact .inr ⟨value, .inr (.inr paid)⟩

theorem Metered.discount {other : Nat → Bool} (s : Metered fee w k n d h)
    (less : ∀ i, other i = true → fee i = true) : Metered other w k n d h :=
  CountTree.discount s less

/-- A known defective can be removed without increasing subsequent pool sizes. -/
theorem CountTree.restore (t : CountTree fee w k h P)
    (ok : ∀ X, Q X → X.Nodup ∧ a ∈ X ∧ P (X.erase a)) : CountTree fee w k h Q := by
  induction t generalizing Q with
  | leaf one =>
    apply CountTree.leaf
    intro X Y hx hy
    obtain ⟨_,ax,px⟩ := ok X hx
    obtain ⟨_,ay,py⟩ := ok Y hy
    exact (List.perm_cons_erase ax).trans
      (((one _ _ px py).cons a).trans (List.perm_cons_erase ay).symm)
  | ask q width residual cost small _ _ no yes =>
    have len := List.length_filter_le (· != a) q
    refine .ask (q.filter (· != a)) (Nat.le_trans len width) residual cost
      (small.imp_left (Nat.le_trans len ·)) ?_ ?_
    · apply no
      rintro X ⟨hx,miss⟩
      obtain ⟨nd,ax,px⟩ := ok X hx
      exact ⟨nd,ax,px,mt (erasing nd q).mpr miss⟩
    · apply yes
      rintro X ⟨hx,hit⟩
      obtain ⟨nd,ax,px⟩ := ok X hx
      exact ⟨nd,ax,px,(erasing nd q).mp hit⟩

/-- The leading pair construction preserves every width cap at least two. -/
theorem Metered.pair (hw : 2 ≤ w) (no : Metered fee w k n (d+1) (h+1))
    (yes : Metered fee w k (n+1) d h) : Metered fee w k (n+2) (d+1) (h+2) := by
  refine CountTree.ask [n+1,n] hw (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply CountTree.mono no
    rintro X ⟨⟨nd,sub,len,ps⟩,miss⟩
    refine ⟨nd,?_,len,ps⟩
    intro i ix
    have lt := List.mem_range.mp (sub ix)
    have out : i ∉ [n+1,n] := fun m => miss ⟨i,ix,m⟩
    simp at out
    exact List.mem_range.mpr (by omega)
  · refine CountTree.ask [n+1] (by simp; omega) (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
    · apply CountTree.restore (a := n) yes
      rintro X ⟨⟨⟨nd,sub,len,_⟩,hit⟩,miss⟩
      have out : n+1 ∉ X := fun m => miss ⟨n+1,m,List.mem_cons_self⟩
      rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch] at hit
      have nx : n ∈ X := by simpa [Touch,out] using hit
      refine ⟨nd,nx,nd.erase n,?_,by rw [List.length_erase_of_mem nx,len,Nat.add_sub_cancel],by simp⟩
      intro i ix
      have m := List.erase_subset ix
      have lt := List.mem_range.mp (sub m)
      have diff : i ≠ n+1 := fun e => out (e ▸ m)
      exact List.mem_range.mpr (by omega)
    · apply CountTree.restore (a := n+1) yes
      rintro X ⟨⟨⟨nd,sub,len,_⟩,_⟩,j,jx,jq⟩
      have nx : n+1 ∈ X := (List.mem_singleton.mp jq) ▸ jx
      refine ⟨nd,nx,nd.erase (n+1),?_,
        by rw [List.length_erase_of_mem nx,len,Nat.add_sub_cancel],by simp⟩
      intro i ix
      obtain ⟨diff,m⟩ := nd.mem_erase_iff.mp ix
      have lt := List.mem_range.mp (sub m)
      exact List.mem_range.mpr (by omega)


end HHW.Budget.FirstNegative

namespace HHW.Budget.FirstNegative

variable {fee : Nat → Bool}

open Lower (Touch Valid)
open Lower.Pair

variable {w b c n d h k : Nat} {P Q : List Nat → Prop}

theorem CountTree.weaken (t : CountTree fee w b h P) (bc : b ≤ c) :
    CountTree fee w c h P :=
  t.expand bc (Nat.le_refl _)

theorem CountTree.lift (t : CountTree fee w b h P) (hk : h ≤ k) :
    CountTree fee w b k P := by
  induction t generalizing k with
  | leaf one => exact .leaf one
  | ask q width residual cost small _ _ ih₀ ih₁ =>
    cases k with
    | zero => omega
    | succ k => exact .ask q width residual cost small (ih₀ (by omega)) (ih₁ (by omega))

theorem Metered.weaken (s : Metered fee w b n d h) (bc : b ≤ c) : Metered fee w c n d h :=
  CountTree.weaken s bc

theorem Metered.lift (s : Metered fee w b n d h) (hk : h ≤ k) : Metered fee w b n d k :=
  CountTree.lift s hk

theorem Metered.down_n (s : Metered fee w b (n+1) d h) : Metered fee w b n d h := by
  apply CountTree.mono s
  rintro X ⟨nd, sub, rest⟩
  refine ⟨nd, ?_, rest⟩
  intro i hi
  exact List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp (sub hi)))

namespace Metered

variable {a m : Nat} {q X : List Nat}

private theorem simulate {f : List Nat → List Nat} (t : CountTree fee w m h Q)
    (inj : ∀ X Y, P X → P Y → (f X).Perm (f Y) → X.Perm Y)
    (pull : ∀ q, (∀ X, P X → Touch q (f X)) ∨
      (∃ p : List Nat, p.length = q.length ∧ ∀ X, P X → (Touch q (f X) ↔ Touch p X)))
    (good : ∀ X, P X → Q (f X)) : CountTree fee w m h P := by
  suffices st : CountTree fee w m h (fun X => P X ∧ Q (f X)) from
    st.mono (fun X hx => ⟨hx, good X hx⟩)
  clear good
  induction t with
  | leaf one =>
    exact .leaf (fun X Y hx hy => inj X Y hx.1 hy.1 (one _ _ hx.2 hy.2))
  | ask q width residual cost small _ _ no yes =>
    rcases pull q with constant | ⟨p, len, hp⟩
    · apply CountTree.lift _ (Nat.le_succ _)
      apply CountTree.weaken _ cost
      exact yes.mono (fun X hx => ⟨hx.1, hx.2, constant X hx.1⟩)
    · exact .ask p (by rwa [len]) residual cost (by rwa [len])
        (no.mono (fun X hx => ⟨hx.1.1, hx.1.2, mt (hp X hx.1.1).mp hx.2⟩))
        (yes.mono (fun X hx => ⟨hx.1.1, hx.1.2, (hp X hx.1.1).mpr hx.2⟩))

theorem simulate_a (t : CountTree fee w m h Q) (good : ∀ X, P X → Q (a :: X)) :
    CountTree fee w m h P := by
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

private theorem simulate_b (t : CountTree fee w m h Q) (hab : a ≠ b)
    (fresh : ∀ X, P X → a ∉ X) (good : ∀ X, P X → Q (turn a b X)) :
    CountTree fee w m h P := by
  refine simulate (f := turn a b) t (fun X Y hx hy =>
    turn_perm hab (fresh X hx) (fresh Y hy)) ?_ good
  intro p
  by_cases hb : b ∈ p
  · exact .inl (fun _ _ => turn_hit hb)
  exact .inr ⟨_, List.length_map _, fun X hx => turn_pull (fresh X hx) hb⟩

theorem compress (hab : a ≠ b) (t : CountTree fee w m h Q)
    (nd : ∀ X, P X → X.Nodup) (fresh : ∀ X, P X → a ∉ X)
    (closed : Closed b P) (left : ∀ X, P X → Q (a :: X))
    (right : ∀ X, P X → Q (turn a b X)) : CountTree fee w m (h-1) P := by
  induction t generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => (one _ _ (left X hx) (left Y hy)).cons_inv)
  | @ask m c j k Q q width residual cost small no yes ihno ihyes =>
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
      refine .ask q width residual cost small ?_ ?_
      · exact ihno (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_no closed q)
          (fun X hx => ⟨left X hx.1, fun hit => (touch_cons.mp hit).elim aq hx.2⟩)
          (fun X hx => ⟨right X hx.1, mt (turn_outside aq bq).mp hx.2⟩)
      · exact ihyes (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (closed_yes closed bq)
          (fun X hx => ⟨left X hx.1, touch_cons.mpr (.inr hx.2)⟩)
          (fun X hx => ⟨right X hx.1, (turn_outside aq bq).mpr hx.2⟩)

theorem compressLast (hd : d+1 < n+1) (lt : b < n)
    (s : CountTree fee w m h (Valid (List.range (n+1)) (d+1) [[n,b]])) :
    ∃ k, h = k+1 ∧ Metered fee w m n d k := by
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

theorem compressFull (hd : d+1 < n+1) (s : Metered fee w b (n+1) (d+1) h) :
    ∃ k, h = k+1 ∧ Metered fee w b n d k := by
  apply compressLast hd (by omega : 0 < n)
  exact CountTree.mono s (fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1, by simp⟩)

open Split (swap swap_twice touch_swap swap_valid into_smaller nodup_swap)
private theorem swapTree (a b : Nat) (t : CountTree fee w m h P)
    (ok : ∀ X, Q X → P (X.map (swap a b))) : CountTree fee w m h Q := by
  refine simulate (f := (·.map (swap a b))) t ?_ ?_ ok
  · intro X Y _ _ same
    simpa only [swap_twice] using same.map (swap a b)
  · exact fun _ => .inr ⟨_, List.length_map _, fun _ _ => touch_swap a b⟩

theorem negative (sub : q ⊆ List.range n) (nd : q.Nodup)
    (t : CountTree fee w m h (fun X => Valid (List.range n) d [] X ∧ ¬ Touch q X)) :
    Metered fee w m (n-q.length) d h := by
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
    (t : CountTree fee w m h (fun X => Valid (List.range (n+1)) (d+1) [] X ∧ Touch q X)) :
    ∃ k, h = k+1 ∧ Metered fee w m n d k := by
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
theorem first (hd : d+1 < n+1) (s : Metered fee w b (n+1) (d+1) (h+1)) :
    ∃ c q, q ≤ w ∧ c ≤ b ∧ (q ≤ 2 ∨ c+2 ≤ b) ∧ Metered fee w b (n+1-q) (d+1) h ∧
      (2 ≤ q → ∃ k, h = k+1 ∧ Metered fee w c n d k) := by
  cases s with
  | leaf one =>
    obtain ⟨_, hk, _⟩ := compressFull hd (.leaf one : CountTree fee w b 0 _)
    omega
  | @ask _ c j _ _ p width residual cost small no yes =>
    let q := (List.range (n+1)).filter (fun i => i ∈ p)
    have sub : q ⊆ List.range (n+1) := (List.filter_sublist ..).subset
    have nd : q.Nodup := List.nodup_range.sublist (List.filter_sublist ..)
    have qp : q ⊆ p := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
    have len := nd.length_le_of_subset qp
    refine ⟨c, q.length, Nat.le_trans len width, cost, small.imp (Nat.le_trans len ·) And.left, ?_, ?_⟩
    · apply negative sub nd
      apply (no.weaken residual).mono
      rintro X ⟨hx, miss⟩
      refine ⟨hx, ?_⟩
      rintro ⟨i, ix, ip⟩
      exact miss ⟨i, ix, List.mem_filter.mpr ⟨hx.2.1 ix, decide_eq_true ip⟩⟩
    · intro big
      apply positive hd sub nd big
      apply yes.mono
      rintro X ⟨hx, i, ix, iq⟩
      exact ⟨hx, i, ix, qp iq⟩

end Metered
end HHW.Budget.FirstNegative
