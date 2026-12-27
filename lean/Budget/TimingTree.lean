import Budget.TimingPrice
import Budget.CapGrowth

/-!
# A tree with a negative ninth answer before any tenth large test

The remaining allowance normally drops by one on a large answer.
At allowance two a positive uses both remaining units.
-/

namespace HHW.Budget.FirstNegative.Timing

open HHW.Lower (Valid Touch)

inductive ClockTree (w : Nat) : Nat → Nat → (List Nat → Prop) → Prop where
  | leaf {k h : Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y) : ClockTree w k h P
  | ask {k c j h : Nat} {P : List Nat → Prop} (q : List Nat)
      (width : q.length ≤ w) (residual : j ≤ k) (cost : c ≤ k)
      (small : q.length ≤ 2 ∨ j < k ∧ c < k ∧ (k = 2 → c = 0))
      (no : ClockTree w j h (fun X => P X ∧ ¬ Touch q X))
      (yes : ClockTree w c h (fun X => P X ∧ Touch q X)) :
      ClockTree w k (h+1) P

/-- Distinguish the exact layer under a width cap and ordered allowance. -/
def Timed (w k n d h : Nat) : Prop :=
  ClockTree w k h (Valid (List.range n) d [])

variable {w k n d h a : Nat} {P Q : List Nat → Prop}

theorem ClockTree.mono (t : ClockTree w k h P) (sub : ∀ X, Q X → P X) :
    ClockTree w k h Q := by
  induction t generalizing Q with
  | leaf one => exact .leaf (fun X Y hx hy => one X Y (sub X hx) (sub Y hy))
  | ask q width residual cost small _ _ no yes =>
    exact .ask q width residual cost small (no (fun X hx => ⟨sub X hx.1,hx.2⟩))
      (yes (fun X hx => ⟨sub X hx.1,hx.2⟩))

theorem ClockTree.expand {v b : Nat} (t : ClockTree w k h P) (budget : k ≤ b)
    (width : w ≤ v) : ClockTree v b h P := by
  induction t generalizing b with
  | leaf one => exact .leaf one
  | @ask k c j h P q size residual cost small _ _ no yes =>
    exact .ask q (Nat.le_trans size width) (Nat.le_trans residual budget)
      (Nat.le_trans cost budget) (small.imp_right (by omega))
      (no (Nat.le_refl _)) (yes (Nat.le_refl _))

theorem ClockTree.pair_only (hw : 2 ≤ w) (t : Budget.Tree 0 h P) : ClockTree w k h P := by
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

/-- A known defective can be removed without increasing subsequent pool sizes. -/
theorem ClockTree.restore (t : ClockTree w k h P)
    (ok : ∀ X, Q X → X.Nodup ∧ a ∈ X ∧ P (X.erase a)) : ClockTree w k h Q := by
  induction t generalizing Q with
  | leaf one =>
    apply ClockTree.leaf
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
theorem Timed.pair (hw : 2 ≤ w) (no : Timed w k n (d+1) (h+1))
    (yes : Timed w k (n+1) d h) : Timed w k (n+2) (d+1) (h+2) := by
  refine ClockTree.ask [n+1,n] hw (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply ClockTree.mono no
    rintro X ⟨⟨nd,sub,len,ps⟩,miss⟩
    refine ⟨nd,?_,len,ps⟩
    intro i ix
    have lt := List.mem_range.mp (sub ix)
    have out : i ∉ [n+1,n] := fun m => miss ⟨i,ix,m⟩
    simp at out
    exact List.mem_range.mpr (by omega)
  · refine ClockTree.ask [n+1] (by simp; omega) (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
    · apply ClockTree.restore (a := n) yes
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
    · apply ClockTree.restore (a := n+1) yes
      rintro X ⟨⟨⟨nd,sub,len,_⟩,_⟩,j,jx,jq⟩
      have nx : n+1 ∈ X := (List.mem_singleton.mp jq) ▸ jx
      refine ⟨nd,nx,nd.erase (n+1),?_,
        by rw [List.length_erase_of_mem nx,len,Nat.add_sub_cancel],by simp⟩
      intro i ix
      obtain ⟨diff,m⟩ := nd.mem_erase_iff.mp ix
      have lt := List.mem_range.mp (sub m)
      exact List.mem_range.mpr (by omega)


/-- A total bound strictly below the available amount suffices.
    Zero and one need no extra unit. -/
def slack (k : Nat) : Nat := if k ≤ 1 then k else k+1

theorem ClockTree.ofCapped (s : CappedTree w k h P) : ClockTree w (slack k) h P := by
  induction s with
  | leaf one => exact .leaf one
  | @ask k c h P q size le small _ _ no yes =>
    have mono : slack c ≤ slack k := by unfold slack; split <;> split <;> omega
    exact .ask q size mono mono
      (small.imp_right (by unfold slack; split <;> split <;> omega)) no yes

theorem ClockTree.lift {b : Nat} (t : ClockTree w k h P) (le : h ≤ b) :
    ClockTree w k b P := by
  induction t generalizing b with
  | leaf one => exact .leaf one
  | ask q width residual cost small _ _ ih₀ ih₁ =>
    cases b with
    | zero => omega
    | succ b => exact .ask q width residual cost small (ih₀ (by omega)) (ih₁ (by omega))

theorem Timed.lift {b : Nat} (s : Timed w k n d h) (le : h ≤ b) : Timed w k n d b :=
  ClockTree.lift s le

def clock : List Bool → Nat
  | [] => 0
  | false :: xs => clock xs + 1
  | true :: xs => if clock xs = 1 then 3 else clock xs + 1

open Bridge (vec idx idx_len idx_vec vec_len pool_vec)
open Joint (width)

variable {b : Nat}

namespace Timed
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
    (t : ClockTree w b h P) (len : ∀ xs, Q xs → xs.length = n)
    (sub : ∀ xs, Q xs → P (idx xs)) :
    ∃ u : ORTree n, u.height ≤ h ∧ width u ≤ w ∧ u.Pruned Q ∧
      ∀ xs, Q xs → u.eval xs = xs ∧ clock (largeAnswers u xs) ≤ b := by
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
      refine ⟨by simpa [ORTree.eval, he] using eq,?_⟩
      by_cases big : 3 ≤ p.items.count true
      · simp only [largeAnswers,he,Bool.false_eq_true,if_false,big,if_true,clock]
        omega
      · simp only [largeAnswers,he,Bool.false_eq_true,if_false,big]
        omega
    | true =>
      obtain ⟨eq, bound⟩ := ev xs ⟨hx, he⟩
      refine ⟨by simpa [ORTree.eval, he] using eq,?_⟩
      by_cases big : 3 ≤ p.items.count true
      · simp only [largeAnswers,he,if_true,big,clock]
        split <;> omega
      · simp only [largeAnswers,he,if_true,big,if_false]
        omega

/-- Interpret the resource bounds on a pruned concrete tree. -/
theorem exists_tree (s : Timed w b n d h) :
    ∃ u : ORTree n, u.height ≤ h ∧ width u ≤ w ∧
      u.Pruned (fun xs => xs.length = n ∧ xs.count true = d) ∧
      ∀ xs, xs.length = n → xs.count true = d →
        u.eval xs = xs ∧ clock (largeAnswers u xs) ≤ b := by
  let Q (xs : List Bool) := xs.length = n ∧ xs.count true = d
  have sub : ∀ xs, Q xs → Valid (List.range n) d [] (idx xs) := by
    rintro xs ⟨rfl, rfl⟩
    exact ⟨idx_nd _, idx_sub _, idx_len _, by simp⟩
  obtain ⟨u, hu, wu, pu, ok⟩ := compile s (fun _ hx => hx.1) sub
  exact ⟨u, hu, wu, pu, fun xs hn hd => ok xs ⟨hn, hd⟩⟩


end Timed
end HHW.Budget.FirstNegative.Timing
