import Budget.Base
import Concrete

/-!
# Concrete trees with pathwise limits

The functions `tests` and `large` count queries on the path taken by a
given Boolean input, including its final test. Legal pools are nonempty
Boolean vectors of length n, so their sizes count distinct in-range items.
The equivalence below imposes no conditions on unreachable branches.
-/

namespace HHW.Budget

open Lower (Touch Valid)

variable {n b d h : Nat}

def tests : ORTree n → List Bool → Nat
  | .leaf .., _ => 0
  | .ask p no yes, xs =>
      (if poolOr p.items xs then tests yes xs else tests no xs) + 1

def charge (p : Pool n) : Nat := if p.items.count true ≤ 2 then 0 else 1

def large : ORTree n → List Bool → Nat
  | .leaf .., _ => 0
  | .ask p no yes, xs =>
      (if poolOr p.items xs then large yes xs else large no xs) + charge p

theorem tests_le_height (t : ORTree n) (xs : List Bool) : tests t xs ≤ t.height := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask p no yes ihn ihy =>
    rw [tests, ORTree.height]
    split <;> omega

namespace Bridge

def idx (xs : List Bool) : List Nat :=
  (List.range xs.length).filter (fun i => xs[i]? == some true)

def vec (n : Nat) (X : List Nat) : List Bool :=
  (List.range n).map (fun i => decide (i ∈ X))

private theorem idx_mem {i : Nat} {xs : List Bool} :
    i ∈ idx xs ↔ xs[i]? = some true := by
  unfold idx
  rw [List.mem_filter, List.mem_range, beq_iff_eq]
  exact ⟨And.right, fun h => ⟨(List.getElem?_eq_some_iff.mp h).choose, h⟩⟩

private theorem idx_sub (xs : List Bool) : idx xs ⊆ List.range xs.length :=
  (List.filter_sublist ..).subset

private theorem idx_nd (xs : List Bool) : (idx xs).Nodup :=
  List.nodup_range.sublist (List.filter_sublist ..)

theorem idx_len (xs : List Bool) : (idx xs).length = xs.count true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold idx at *
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    cases a <;> simp [Function.comp_def, ih]

theorem vec_len (n : Nat) (X : List Nat) : (vec n X).length = n := by
  simp [vec]

private theorem vec_bit {i : Nat} {X : List Nat} :
    (vec n X)[i]? = some true ↔ i < n ∧ i ∈ X := by
  by_cases hi : i < n
  · simp [vec, hi]
  · rw [List.getElem?_eq_none (by rw [vec_len]; omega)]
    simp [hi]

theorem idx_vec {X : List Nat} (nd : X.Nodup) (sub : X ⊆ List.range n) :
    (idx (vec n X)).Perm X := by
  apply (List.perm_ext_iff_of_nodup (idx_nd _) nd).mpr
  intro i
  rw [idx_mem, vec_bit]
  exact ⟨And.right, fun m => ⟨List.mem_range.mp (sub m), m⟩⟩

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

theorem pool_vec {X : List Nat} (sub : X ⊆ List.range n) (p : Pool n) :
    poolOr p.items (vec n X) = true ↔ Touch (idx p.items) X := by
  rw [poolOr_eq_true_iff]
  constructor
  · rintro ⟨i, hp, hx⟩
    exact ⟨i, (vec_bit.mp hx).2, idx_mem.mpr hp⟩
  · rintro ⟨i, hx, hp⟩
    exact ⟨i, idx_mem.mp hp, vec_bit.mpr ⟨List.mem_range.mp (sub hx), hx⟩⟩

private theorem compile {P : List Nat → Prop} {Q : List Bool → Prop}
    (t : Tree b h P) (len : ∀ xs, Q xs → xs.length = n)
    (sub : ∀ xs, Q xs → P (idx xs)) :
    ∃ u : ORTree n, u.height ≤ h ∧ u.Pruned Q ∧
      ∀ xs, Q xs → u.eval xs = xs ∧ large u xs ≤ b := by
  classical
  induction t generalizing Q with
  | leaf one =>
    by_cases existsQ : ∃ xs, Q xs
    · obtain ⟨xs, hx⟩ := existsQ
      refine ⟨.leaf xs (len xs hx), Nat.zero_le _, trivial, ?_⟩
      intro ys hy
      have eq := vec_perm (n := n) (one _ _ (sub xs hx) (sub ys hy))
      rw [vec_idx (len xs hx), vec_idx (len ys hy)] at eq
      exact ⟨eq, Nat.zero_le _⟩
    · refine ⟨.leaf (List.replicate n false) List.length_replicate,
        Nat.zero_le _, trivial, fun xs hx => False.elim (existsQ ⟨xs, hx⟩)⟩
  | @ask b c h P q cost small _ _ no yes =>
    let branch (z : Bool) (xs : List Bool) := Q xs ∧ poolOr (vec n q) xs = z
    by_cases pos : ∃ xs, branch true xs
    case neg =>
      obtain ⟨u, hu, pu, ok⟩ := no len (fun xs hx =>
        ⟨sub xs hx, fun hit => pos ⟨xs, hx, (pool_idx (len xs hx) q).mpr hit⟩⟩)
      exact ⟨u, Nat.le_succ_of_le hu, pu,
        fun xs hx => ⟨(ok xs hx).1, Nat.le_trans (ok xs hx).2 cost⟩⟩
    by_cases neg : ∃ xs, branch false xs
    case neg =>
      obtain ⟨u, hu, pu, ok⟩ := yes len (fun xs hx =>
        ⟨sub xs hx, (pool_idx (len xs hx) q).mp
          (by
            cases he : poolOr (vec n q) xs with
            | false => exact False.elim (neg ⟨xs, hx, he⟩)
            | true => rfl)⟩)
      exact ⟨u, Nat.le_succ_of_le hu, pu,
        fun xs hx => ⟨(ok xs hx).1, Nat.le_trans (ok xs hx).2 cost⟩⟩
    have nonempty : true ∈ vec n q := by
      obtain ⟨xs, _, hp⟩ := pos
      obtain ⟨_, hq, _⟩ := (poolOr_eq_true_iff ..).mp hp
      exact List.mem_of_getElem? hq
    let p : Pool n := ⟨vec n q, vec_len .., nonempty⟩
    have budget : c + charge p ≤ b := by
      change c + (if (vec n q).count true ≤ 2 then 0 else 1) ≤ b
      have := vec_size n q
      split <;> omega
    obtain ⟨u, hu, pu, eu⟩ := no (Q := branch false) (fun xs hx => len xs hx.1)
      (fun xs hx => ⟨sub xs hx.1, mt (pool_idx (len xs hx.1) q).mpr
        (Bool.eq_false_iff.mp hx.2)⟩)
    obtain ⟨v, hv, pv, ev⟩ := yes (Q := branch true) (fun xs hx => len xs hx.1)
      (fun xs hx => ⟨sub xs hx.1, (pool_idx (len xs hx.1) q).mp hx.2⟩)
    refine ⟨.ask p u v, Nat.succ_le_succ (Nat.max_le.mpr ⟨hu, hv⟩),
      ⟨neg, pos, pu, pv⟩, ?_⟩
    intro xs hx
    cases he : poolOr p.items xs with
    | false =>
      obtain ⟨eq, count⟩ := eu xs ⟨hx, he⟩
      simp only [ORTree.eval, large, he, Bool.false_eq_true, if_false]
      exact ⟨eq, by omega⟩
    | true =>
      obtain ⟨eq, count⟩ := ev xs ⟨hx, he⟩
      simp only [ORTree.eval, large, he, if_true]
      exact ⟨eq, by omega⟩

private theorem replay {P : List Nat → Prop} (u : ORTree n)
    (valid : ∀ X, P X → X.Nodup ∧ X ⊆ List.range n)
    (ok : ∀ X, P X → u.eval (vec n X) = vec n X ∧
      tests u (vec n X) ≤ h ∧ large u (vec n X) ≤ b) : Tree b h P := by
  classical
  induction u generalizing P b h with
  | leaf ans _ =>
    apply Tree.leaf
    intro X Y hx hy
    have eq : vec n X = vec n Y := (ok X hx).1.symm.trans (ok Y hy).1
    have px := idx_vec (valid X hx).1 (valid X hx).2
    rw [eq] at px
    exact px.symm.trans (idx_vec (valid Y hy).1 (valid Y hy).2)
  | ask p no yes ihNo ihYes =>
    by_cases inhabited : ∃ X, P X
    case neg =>
      exact .leaf (fun X _ hx _ => False.elim (inhabited ⟨X, hx⟩))
    obtain ⟨X, hx⟩ := inhabited
    have sample := (ok X hx).2
    rw [tests, large] at sample
    have le : charge p ≤ b := by omega
    cases h with
    | zero => omega
    | succ h =>
      have cost : (idx p.items).length ≤ 2 ∨ b - charge p < b := by
        rw [idx_len]
        by_cases small : p.items.count true ≤ 2
        · exact Or.inl small
        · rw [charge, if_neg small] at le ⊢
          omega
      refine .ask (idx p.items) (Nat.sub_le _ (charge p)) cost ?_ ?_
      · apply ihNo (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, miss⟩
        have e : poolOr p.items (vec n Y) = false :=
          Bool.eq_false_iff.mpr (mt (pool_vec (valid Y hy).2 p).mp miss)
        have o := ok Y hy
        simp only [ORTree.eval, tests, large, e, Bool.false_eq_true, if_false] at o
        exact ⟨o.1, by omega, by omega⟩
      · apply ihYes (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, hit⟩
        have e := (pool_vec (valid Y hy).2 p).mpr hit
        have o := ok Y hy
        simp only [ORTree.eval, tests, large, e, if_true] at o
        exact ⟨o.1, by omega, by omega⟩

end Bridge

open Bridge

/-- Compilation produces a legal tree without forced tests. -/
theorem Solvable.exists_pruned_tree (s : Solvable b n d h) :
    ∃ u : ORTree n, u.height ≤ h ∧
      u.Pruned (fun xs => xs.length = n ∧ xs.count true = d) ∧
      ∀ xs, xs.length = n → xs.count true = d → u.eval xs = xs ∧ large u xs ≤ b := by
  let Q (xs : List Bool) := xs.length = n ∧ xs.count true = d
  have sub : ∀ xs, Q xs → Valid (List.range n) d [] (idx xs) := by
    rintro xs ⟨rfl, rfl⟩
    exact ⟨idx_nd _, idx_sub _, idx_len _, by simp⟩
  obtain ⟨u, hu, pu, ok⟩ := compile s (fun _ hx => hx.1) sub
  exact ⟨u, hu, pu, fun xs hn hd => ok xs ⟨hn, hd⟩⟩

/-- Both quotas are checked only on legal inputs. No pruning assumption
    is imposed on the concrete OR tree in this characterization. -/
theorem solvable_iff_exists_tree :
    Solvable b n d h ↔ ∃ u : ORTree n, ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h ∧ large u xs ≤ b := by
  constructor
  · intro s
    obtain ⟨u, hu, _, ok⟩ := s.exists_pruned_tree
    refine ⟨u, ?_⟩
    intro xs hn hd
    have o := ok xs hn hd
    exact ⟨o.1, Nat.le_trans (tests_le_height u xs) hu, o.2⟩
  · rintro ⟨u, ok⟩
    apply replay u (fun X hx => ⟨hx.1, hx.2.1⟩)
    rintro X ⟨nd, sub, len, _⟩
    apply ok _ (vec_len ..)
    rw [← idx_len, (idx_vec nd sub).length_eq, len]

end HHW.Budget
