import Budget.Joint
import Budget.MarkedTrace

/-!
# Concrete meaning of the three resource bounds

The same pruned OR tree has bounded height and pool width. The path
counters for total and positive large tests use the definitions from
`Budget.Concrete` and `Budget.MarkedTrace`.
-/

namespace HHW.Budget.Joint

open Lower (Touch Valid)
open Bridge (vec idx idx_len idx_vec vec_len pool_vec)

variable {w b z n d h : Nat}

/-- Maximum physical pool size over the whole tree. -/
def width : ORTree n → Nat
  | .leaf .. => 0
  | .ask p no yes => max (p.items.count true) (max (width no) (width yes))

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
    (t : JointTree w b z h P) (len : ∀ xs, Q xs → xs.length = n)
    (sub : ∀ xs, Q xs → P (idx xs)) :
    ∃ u : ORTree n, u.height ≤ h ∧ width u ≤ w ∧ u.Pruned Q ∧
      ∀ xs, Q xs → u.eval xs = xs ∧ large u xs ≤ b ∧ positives 3 u xs ≤ z := by
  classical
  induction t generalizing Q with
  | leaf one =>
    by_cases existsQ : ∃ xs, Q xs
    · obtain ⟨xs, hx⟩ := existsQ
      refine ⟨.leaf xs (len xs hx), Nat.zero_le _, Nat.zero_le _, trivial, ?_⟩
      intro ys hy
      have eq := vec_perm (n := n) (one _ _ (sub xs hx) (sub ys hy))
      rw [vec_idx (len xs hx), vec_idx (len ys hy)] at eq
      exact ⟨eq, Nat.zero_le _, Nat.zero_le _⟩
    · refine ⟨.leaf (List.replicate n false) List.length_replicate,
        Nat.zero_le _, Nat.zero_le _, trivial, fun xs hx => False.elim (existsQ ⟨xs, hx⟩)⟩
  | @ask b z c r h P q size cost positive small _ _ no yes =>
    let branch (z : Bool) (xs : List Bool) := Q xs ∧ poolOr (vec n q) xs = z
    by_cases pos : ∃ xs, branch true xs
    case neg =>
      obtain ⟨u, hu, wu, pu, ok⟩ := no len (fun xs hx =>
        ⟨sub xs hx, fun hit => pos ⟨xs, hx, (pool_idx (len xs hx) q).mpr hit⟩⟩)
      exact ⟨u, Nat.le_succ_of_le hu, wu, pu,
        fun xs hx => ⟨(ok xs hx).1, (ok xs hx).2.imp (Nat.le_trans · cost) id⟩⟩
    by_cases neg : ∃ xs, branch false xs
    case neg =>
      obtain ⟨u, hu, wu, pu, ok⟩ := yes len (fun xs hx =>
        ⟨sub xs hx, (pool_idx (len xs hx) q).mp
          (by
            cases he : poolOr (vec n q) xs with
            | false => exact False.elim (neg ⟨xs, hx, he⟩)
            | true => rfl)⟩)
      exact ⟨u, Nat.le_succ_of_le hu, wu, pu,
        fun xs hx => ⟨(ok xs hx).1, (ok xs hx).2.imp (Nat.le_trans · cost) (Nat.le_trans · positive)⟩⟩
    have nonempty : true ∈ vec n q := by
      obtain ⟨xs, _, hp⟩ := pos
      obtain ⟨_, hq, _⟩ := (poolOr_eq_true_iff ..).mp hp
      exact List.mem_of_getElem? hq
    let p : Pool n := ⟨vec n q, vec_len .., nonempty⟩
    have budget : c + charge p ≤ b := by
      change c + (if (vec n q).count true ≤ 2 then 0 else 1) ≤ b
      have := vec_size n q
      split <;> omega
    have chargePos : r + tick 3 (p.items.count true) ≤ z := by
      change r + (if 3 ≤ (vec n q).count true then 1 else 0) ≤ z
      have := vec_size n q
      split <;> omega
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
      obtain ⟨eq, count, score⟩ := eu xs ⟨hx, he⟩
      simp only [ORTree.eval, large, positives, he, Bool.false_eq_true, if_false]
      exact ⟨eq, by omega, by omega⟩
    | true =>
      obtain ⟨eq, count, score⟩ := ev xs ⟨hx, he⟩
      simp only [ORTree.eval, large, positives, he, if_true]
      exact ⟨eq, by omega, by omega⟩

/-- Interpret the resource bounds on a pruned concrete tree. -/
theorem exists_tree (s : Joint w b z n d h) :
    ∃ u : ORTree n, u.height ≤ h ∧ width u ≤ w ∧
      u.Pruned (fun xs => xs.length = n ∧ xs.count true = d) ∧
      ∀ xs, xs.length = n → xs.count true = d →
        u.eval xs = xs ∧ large u xs ≤ b ∧ positives 3 u xs ≤ z := by
  let Q (xs : List Bool) := xs.length = n ∧ xs.count true = d
  have sub : ∀ xs, Q xs → Valid (List.range n) d [] (idx xs) := by
    rintro xs ⟨rfl, rfl⟩
    exact ⟨idx_nd _, idx_sub _, idx_len _, by simp⟩
  obtain ⟨u, hu, wu, pu, ok⟩ := compile s (fun _ hx => hx.1) sub
  exact ⟨u, hu, wu, pu, fun xs hn hd => ok xs ⟨hn, hd⟩⟩

private theorem replay {P : List Nat → Prop} (u : ORTree n) (wu : width u ≤ w)
    (valid : ∀ X, P X → X.Nodup ∧ X ⊆ List.range n)
    (ok : ∀ X, P X → u.eval (vec n X) = vec n X ∧ tests u (vec n X) ≤ h ∧
      large u (vec n X) ≤ b ∧ positives 3 u (vec n X) ≤ z) :
    JointTree w b z h P := by
  classical
  induction u generalizing P b z h with
  | leaf ans _ =>
    apply JointTree.leaf
    intro X Y hx hy
    have eq : vec n X = vec n Y := (ok X hx).1.symm.trans (ok Y hy).1
    have px := idx_vec (valid X hx).1 (valid X hx).2
    rw [eq] at px
    exact px.symm.trans (idx_vec (valid Y hy).1 (valid Y hy).2)
  | ask p no yes ihNo ihYes =>
    rw [width, Nat.max_le, Nat.max_le] at wu
    obtain ⟨size,wn,wy⟩ := wu
    by_cases active : ∃ X, P X ∧ Touch (idx p.items) X
    case neg =>
      apply ihNo wn valid
      intro X hx
      have e : poolOr p.items (vec n X) = false :=
        Bool.eq_false_iff.mpr (fun hit => active ⟨X,hx,(pool_vec (valid X hx).2 p).mp hit⟩)
      have o := ok X hx
      simp only [ORTree.eval, tests, large, positives, e, Bool.false_eq_true, if_false] at o
      exact ⟨o.1, by omega, by omega, o.2.2.2⟩
    obtain ⟨X,hx,hit⟩ := active
    have sample := (ok X hx).2
    have e := (pool_vec (valid X hx).2 p).mpr hit
    simp only [tests, large, positives, e, if_true] at sample
    cases h with
    | zero => omega
    | succ h =>
      have cost : (idx p.items).length ≤ 2 ∨
          b - charge p < b ∧ z - tick 3 (p.items.count true) < z := by
        rw [idx_len]
        by_cases small : p.items.count true ≤ 2
        · exact Or.inl small
        · rw [charge, tick, if_neg small, if_pos (by omega : 3 ≤ p.items.count true)] at sample ⊢
          omega
      refine .ask (idx p.items) (by rwa [idx_len]) (Nat.sub_le ..) (Nat.sub_le ..) cost ?_ ?_
      · apply ihNo wn (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, miss⟩
        have en : poolOr p.items (vec n Y) = false :=
          Bool.eq_false_iff.mpr (mt (pool_vec (valid Y hy).2 p).mp miss)
        have o := ok Y hy
        simp only [ORTree.eval, tests, large, positives, en, Bool.false_eq_true, if_false] at o
        exact ⟨o.1, by omega, by omega, o.2.2.2⟩
      · apply ihYes wy (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, touch⟩
        have ey := (pool_vec (valid Y hy).2 p).mpr touch
        have o := ok Y hy
        simp only [ORTree.eval, tests, large, positives, ey, if_true] at o
        exact ⟨o.1, by omega, by omega, by omega⟩

/-- Both large-test counters and the height need only hold on legal inputs. -/
theorem iff_exists_tree :
    Joint w b z n d h ↔ ∃ u : ORTree n, width u ≤ w ∧
      ∀ xs, xs.length = n → xs.count true = d →
        u.eval xs = xs ∧ tests u xs ≤ h ∧ large u xs ≤ b ∧ positives 3 u xs ≤ z := by
  constructor
  · intro s
    obtain ⟨u, hu, wu, _, ok⟩ := s.exists_tree
    refine ⟨u, wu, ?_⟩
    intro xs hn hd
    have o := ok xs hn hd
    exact ⟨o.1, Nat.le_trans (tests_le_height u xs) hu, o.2⟩
  · rintro ⟨u, wu, ok⟩
    apply replay u wu (fun X hx => ⟨hx.1, hx.2.1⟩)
    rintro X ⟨nd, sub, len, _⟩
    apply ok _ (vec_len ..)
    rw [← idx_len, (idx_vec nd sub).length_eq, len]

#print axioms iff_exists_tree

end HHW.Budget.Joint
