import Budget.FirstNegativeGrowth
import Budget.JointConcrete

/-!
# Concrete costs and the common-path consequence

All activity conditions apply only to inputs of the promised weight.
The exclusion at 29 items is an explicit parameter of the final results.
-/

namespace HHW.Budget.FirstNegative

variable {fee : Nat → Bool}
open Lower (Touch Valid)
open Bridge (vec idx idx_len idx_vec vec_len pool_vec)
open SamePath (negatives)
open Joint (width)

variable {w b n d h r : Nat}

/-- Count negatives selected by the number of large positives that follow. -/
def selected (fee : Nat → Bool) : ORTree n → List Bool → Nat
  | .leaf .., _ => 0
  | .ask p no yes, x =>
      if poolOr p.items x then selected fee yes x
      else selected fee no x +
        if 3 ≤ p.items.count true ∧ fee (positives 3 no x) then 1 else 0

def rating (fee : Nat → Bool) (t : ORTree n) (x : List Bool) : Nat :=
  2 * positives 3 t x + min 1 (selected fee t x)

theorem rating_odd (t : ORTree n) (x : List Bool) :
    rating fee t x ≤ 2*b+1 ↔ positives 3 t x ≤ b := by
  unfold rating
  omega

def allFees (_ : Nat) : Bool := true
def lastFee (j : Nat) : Bool := j == 1

theorem all_selected (t : ORTree n) (x : List Bool) :
    selected allFees t x = negatives 3 t x := by
  induction t with
  | leaf => rfl
  | ask p no yes hn hy => simp [selected, negatives, hn, hy, allFees, tick]

abbrev score (t : ORTree n) (x : List Bool) := rating allFees t x
abbrev Quota := Metered allFees

theorem score_even (t : ORTree n) (x : List Bool) :
    score t x ≤ 2*b ↔ SamePath.cost 3 t x ≤ b := by
  rw [score, rating, all_selected, SamePath.cost]
  omega

theorem score_odd (t : ORTree n) (x : List Bool) :
    score t x ≤ 2*b+1 ↔ positives 3 t x ≤ b :=
  rating_odd t x

private theorem stepNo {j z c v : Nat} (bound : 2*z+min 1 v ≤ j)
    (le : j ≤ b) (small : c ≤ 2 ∨ b%2=1 ∨ fee (b/2)=false ∨ j<b) :
    2*z+min 1 (v + if 3 ≤ c ∧ fee z then 1 else 0) ≤ b := by
  split
  · next e =>
      have : fee z = true := e.2
      by_cases eq : z = b/2
      · rw [eq] at this
        simp [this] at small
        omega
      · omega
  · omega

private theorem childNo {z c v : Nat}
    (bound : 2*z+min 1 (v + if 3 ≤ c ∧ fee z then 1 else 0) ≤ b) :
    2*z+min 1 v ≤ (if c ≤ 2 ∨ b%2=1 ∨ fee (b/2)=false then b else b-1) := by
  split
  · split at bound <;> omega
  · next e =>
      by_cases eq : z = b/2
      · have flag : fee z = true := by
          rw [eq]
          cases hf : fee (b/2) with
          | false => exact False.elim (e (.inr (.inr hf)))
          | true => rfl
        rw [if_pos (And.intro (by omega : 3 ≤ c) flag)] at bound
        omega
      · split at bound <;> omega

theorem path_width_le (t : ORTree n) (x : List Bool) :
    SamePath.width t x ≤ width t := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask p no yes hn hy =>
    rw [SamePath.width, Joint.width]
    split <;> omega

namespace Metered
private theorem idx_mem {i : Nat} {xs : List Bool} :
    i ∈ idx xs ↔ xs[i]? = some true := by
  unfold idx
  rw [List.mem_filter, List.mem_range, beq_iff_eq]
  exact ⟨And.right, fun h => ⟨(List.getElem?_eq_some_iff.mp h).choose, h⟩⟩

private theorem idx_sub (xs : List Bool) : idx xs ⊆ List.range xs.length :=
  (List.filter_sublist ..).subset

private theorem idx_nd (xs : List Bool) : (idx xs).Nodup :=
  List.nodup_range.sublist (List.filter_sublist ..)

private theorem vec_bit {i : Nat} {X : List Nat} :
    (vec n X)[i]? = some true ↔ i < n ∧ i ∈ X := by
  by_cases hi : i < n
  · simp [vec, hi]
  · rw [List.getElem?_eq_none (by rw [vec_len]; omega)]
    simp [hi]

private theorem vec_perm {X Y : List Nat} (perm : X.Perm Y) : vec n X = vec n Y := by
  apply List.map_congr_left
  intro i _
  simp [perm.mem_iff]

private theorem vec_idx {xs : List Bool} (len : xs.length = n) : vec n (idx xs) = xs := by
  apply List.ext_getElem (by rw [vec_len, len])
  intro i hv hx
  have hi : i < n := len ▸ hx
  simp [vec, List.getElem_range, idx_mem, List.getElem?_eq_getElem hx]

private theorem vec_size (n : Nat) (q : List Nat) : (vec n q).count true ≤ q.length := by
  rw [← idx_len]
  exact (idx_nd _).length_le_of_subset (fun _ h => (vec_bit.mp (idx_mem.mp h)).2)

private theorem pool_idx {xs : List Bool} (len : xs.length = n) (q : List Nat) :
    poolOr (vec n q) xs = true ↔ Touch q (idx xs) := by
  rw [poolOr_eq_true_iff]
  constructor
  · rintro ⟨i, hq, hx⟩
    exact ⟨i, idx_mem.mpr hx, (vec_bit.mp hq).2⟩
  · rintro ⟨i, hx, hq⟩
    have hi := List.mem_range.mp (idx_sub xs hx)
    exact ⟨i, vec_bit.mpr ⟨by omega, hq⟩, idx_mem.mp hx⟩

private theorem compile {P : List Nat → Prop} {Q : List Bool → Prop}
    (t : CountTree fee w b h P) (len : ∀ xs, Q xs → xs.length = n)
    (sub : ∀ xs, Q xs → P (idx xs)) :
    ∃ u : ORTree n, u.height ≤ h ∧ width u ≤ w ∧ u.Pruned Q ∧
      ∀ xs, Q xs → u.eval xs = xs ∧ rating fee u xs ≤ b := by
  classical
  induction t generalizing Q with
  | leaf one =>
    by_cases existsQ : ∃ xs, Q xs
    · obtain ⟨xs, hx⟩ := existsQ
      refine ⟨.leaf xs (len xs hx), Nat.zero_le _, Nat.zero_le _, trivial, ?_⟩
      intro ys hy
      have eq := vec_perm (n := n) (one _ _ (sub xs hx) (sub ys hy))
      rw [vec_idx (len xs hx), vec_idx (len ys hy)] at eq
      exact ⟨eq, Nat.zero_le _⟩
    · refine ⟨.leaf (List.replicate n false) List.length_replicate,
        Nat.zero_le _, Nat.zero_le _, trivial, fun xs hx => False.elim (existsQ ⟨xs, hx⟩)⟩
  | @ask b c j h P q size residual cost small _ _ no yes =>
    let branch (z : Bool) (xs : List Bool) := Q xs ∧ poolOr (vec n q) xs = z
    by_cases pos : ∃ xs, branch true xs
    case neg =>
      obtain ⟨u, hu, wu, pu, ok⟩ := no len (fun xs hx =>
        ⟨sub xs hx, fun hit => pos ⟨xs, hx, (pool_idx (len xs hx) q).mpr hit⟩⟩)
      exact ⟨u, Nat.le_succ_of_le hu, wu, pu,
        fun xs hx => ⟨(ok xs hx).1, Nat.le_trans (ok xs hx).2 residual⟩⟩
    by_cases neg : ∃ xs, branch false xs
    case neg =>
      obtain ⟨u, hu, wu, pu, ok⟩ := yes len (fun xs hx =>
        ⟨sub xs hx, (pool_idx (len xs hx) q).mp
          (by
            cases he : poolOr (vec n q) xs with
            | false => exact False.elim (neg ⟨xs, hx, he⟩)
            | true => rfl)⟩)
      exact ⟨u, Nat.le_succ_of_le hu, wu, pu,
        fun xs hx => ⟨(ok xs hx).1, Nat.le_trans (ok xs hx).2 cost⟩⟩
    have nonempty : true ∈ vec n q := by
      obtain ⟨xs, _, hp⟩ := pos
      obtain ⟨_, hq, _⟩ := (poolOr_eq_true_iff ..).mp hp
      exact List.mem_of_getElem? hq
    let p : Pool n := ⟨vec n q, vec_len .., nonempty⟩
    have count : p.items.count true ≤ q.length := vec_size n q
    have pw : p.items.count true ≤ w := Nat.le_trans (vec_size n q) size
    obtain ⟨u, hu, wu, pu, eu⟩ := no (Q := branch false) (fun xs hx => len xs hx.1)
      (fun xs hx => ⟨sub xs hx.1, mt (pool_idx (len xs hx.1) q).mpr
        (Bool.eq_false_iff.mp hx.2)⟩)
    obtain ⟨v, hv, wv, pv, ev⟩ := yes (Q := branch true) (fun xs hx => len xs hx.1)
      (fun xs hx => ⟨sub xs hx.1, (pool_idx (len xs hx.1) q).mp hx.2⟩)
    refine ⟨.ask p u v, Nat.succ_le_succ (Nat.max_le.mpr ⟨hu, hv⟩),
      Nat.max_le.mpr ⟨pw,Nat.max_le.mpr ⟨wu,wv⟩⟩, ⟨neg, pos, pu, pv⟩, ?_⟩
    intro xs hx
    cases he : poolOr p.items xs with
    | false =>
      obtain ⟨eq, bound⟩ := eu xs ⟨hx, he⟩
      simp only [ORTree.eval, rating, selected, positives, he, Bool.false_eq_true, if_false]
      refine ⟨eq, ?_⟩
      unfold rating at bound
      apply stepNo bound residual
      rcases small with e | e
      · exact Or.inl (Nat.le_trans count e)
      · exact Or.inr e.2
    | true =>
      obtain ⟨eq, bound⟩ := ev xs ⟨hx, he⟩
      simp only [ORTree.eval, rating, selected, positives, he, if_true]
      refine ⟨eq, ?_⟩
      unfold rating at bound
      unfold tick
      split <;> omega

/-- Interpret the resource bounds on a pruned concrete tree. -/
theorem exists_tree (s : Metered fee w b n d h) :
    ∃ u : ORTree n, u.height ≤ h ∧ width u ≤ w ∧
      u.Pruned (fun xs => xs.length = n ∧ xs.count true = d) ∧
      ∀ xs, xs.length = n → xs.count true = d →
        u.eval xs = xs ∧ rating fee u xs ≤ b := by
  let Q (xs : List Bool) := xs.length = n ∧ xs.count true = d
  have sub : ∀ xs, Q xs → Valid (List.range n) d [] (idx xs) := by
    rintro xs ⟨rfl, rfl⟩
    exact ⟨idx_nd _, idx_sub _, idx_len _, by simp⟩
  obtain ⟨u, hu, wu, pu, ok⟩ := compile s (fun _ hx => hx.1) sub
  exact ⟨u, hu, wu, pu, fun xs hn hd => ok xs ⟨hn, hd⟩⟩


private theorem replay {P : List Nat → Prop} (u : ORTree n)
    (valid : ∀ X, P X → X.Nodup ∧ X ⊆ List.range n)
    (ok : ∀ X, P X → u.eval (vec n X) = vec n X ∧ tests u (vec n X) ≤ h ∧
      SamePath.width u (vec n X) ≤ w ∧ rating fee u (vec n X) ≤ b) :
    CountTree fee w b h P := by
  classical
  induction u generalizing P b h with
  | leaf ans _ =>
    apply CountTree.leaf
    intro X Y hx hy
    have eq : vec n X = vec n Y := (ok X hx).1.symm.trans (ok Y hy).1
    have px := idx_vec (valid X hx).1 (valid X hx).2
    rw [eq] at px
    exact px.symm.trans (idx_vec (valid Y hy).1 (valid Y hy).2)
  | ask p no yes ihNo ihYes =>
    by_cases active : ∃ X, P X ∧ Touch (idx p.items) X
    case neg =>
      apply ihNo valid
      intro X hx
      have e : poolOr p.items (vec n X) = false :=
        Bool.eq_false_iff.mpr (fun hit => active ⟨X,hx,(pool_vec (valid X hx).2 p).mp hit⟩)
      have o := ok X hx
      simp only [ORTree.eval, tests, SamePath.width, rating, selected, positives, e,
        Bool.false_eq_true, if_false] at o
      unfold rating
      refine ⟨o.1, by omega, by omega, ?_⟩
      have bound := o.2.2.2
      split at bound <;> omega
    obtain ⟨X,hx,hit⟩ := active
    have sample := (ok X hx).2
    have e := (pool_vec (valid X hx).2 p).mpr hit
    simp only [tests, SamePath.width, rating, selected, positives, e, if_true] at sample
    have size : (idx p.items).length ≤ w := by rw [idx_len]; omega
    cases h with
    | zero => omega
    | succ h =>
      let c := if p.items.count true ≤ 2 then b else b-2
      let j := if p.items.count true ≤ 2 ∨ b%2=1 ∨ fee (b/2)=false then b else b-1
      have small : (idx p.items).length ≤ 2 ∨ c+2 ≤ b ∧ (b%2=1 ∨ fee (b/2)=false ∨ j<b) := by
        rw [idx_len]
        by_cases few : p.items.count true ≤ 2
        · exact Or.inl few
        · rw [tick, if_pos (by omega : 3 ≤ p.items.count true)] at sample
          refine Or.inr ⟨by unfold c; split <;> omega, ?_⟩
          unfold j
          split
          · next e => exact (e.resolve_left few).imp_right Or.inl
          · exact .inr (.inr (by omega))
      refine .ask (idx p.items) size (by unfold j; split <;> omega)
        (by unfold c; split <;> omega) small ?_ ?_
      · apply ihNo (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, miss⟩
        have en : poolOr p.items (vec n Y) = false :=
          Bool.eq_false_iff.mpr (mt (pool_vec (valid Y hy).2 p).mp miss)
        have o := ok Y hy
        simp only [ORTree.eval, tests, SamePath.width, rating, selected, positives, en,
          Bool.false_eq_true, if_false] at o
        refine ⟨o.1, by omega, by omega, ?_⟩
        exact childNo o.2.2.2
      · apply ihYes (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, touch⟩
        have ey := (pool_vec (valid Y hy).2 p).mpr touch
        have o := ok Y hy
        simp only [ORTree.eval, tests, SamePath.width, rating, selected, positives,
          ey, if_true] at o
        refine ⟨o.1, by omega, by omega, ?_⟩
        unfold rating c
        unfold tick at o
        split <;> split at o <;> omega

/-- Width, height and score need hold on the exact layer only. -/
theorem iff_exists_tree :
    Metered fee w b n d h ↔ ∃ u : ORTree n,
      ∀ xs, xs.length = n → xs.count true = d →
        u.eval xs = xs ∧ tests u xs ≤ h ∧ SamePath.width u xs ≤ w ∧ rating fee u xs ≤ b := by
  constructor
  · intro s
    obtain ⟨u, hu, wu, _, ok⟩ := s.exists_tree
    refine ⟨u, ?_⟩
    intro xs hn hd
    have o := ok xs hn hd
    exact ⟨o.1, Nat.le_trans (tests_le_height u xs) hu,
      Nat.le_trans (path_width_le u xs) wu, o.2⟩
  · rintro ⟨u, ok⟩
    apply replay u (fun X hx => ⟨hx.1, hx.2.1⟩)
    rintro X ⟨nd, sub, len, _⟩
    apply ok _ (vec_len ..)
    rw [← idx_len, (idx_vec nd sub).length_eq, len]

end Metered

theorem Quota.iff_exists_tree :
    Quota w b n d h ↔ ∃ u : ORTree n,
      ∀ xs, xs.length = n → xs.count true = d →
        u.eval xs = xs ∧ tests u xs ≤ h ∧ SamePath.width u xs ≤ w ∧ score u xs ≤ b :=
  Metered.iff_exists_tree

end HHW.Budget.FirstNegative
