import Budget.Equal

/-!
# Two defectives with at most two large tests

For every n ≥ 3 the cost is min (n−1) ⌈(n+7)/3⌉, with an
additional test exactly at n=8, 11, 14. The upper bounds at 10
and 13 use explicit decision trees. Their checks are by kernel
reduction after a proof that every successful check is sound.
-/

namespace HHW.Budget.Equal.TwoTwo

open Lower (Touch Valid avoid count binom)
open Marked (effective sizes)

variable {n m b h k r : Nat} {U p q X : List Nat} {S : List (List Nat)}

section Witnesses

inductive Plan where
  | leaf
  | step (q : List Nat) (no yes : Plan)

open Plan

def hit (q X : List Nat) := X.any fun x => decide (x ∈ q)

private theorem hit_iff : hit q X ↔ Touch q X := by
  simp [hit,Touch]

def candidates (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => i != j).map fun j => [i,j]

private theorem complete (hx : Valid (List.range n) 2 [] X) : X ∈ candidates n := by
  obtain ⟨nd,sub,len,_⟩ := hx
  obtain ⟨i,j,rfl⟩ : ∃ i j, X = [i,j] := by
    match X with
    | [] => simp at len
    | [_] => simp at len
    | i::j::xs =>
      have z : xs.length = 0 := by simp only [List.length_cons] at len; omega
      exact ⟨i,j,by rw [List.length_eq_zero_iff.mp z]⟩
  have ne : i ≠ j := by simpa using nd
  exact List.mem_flatMap.mpr ⟨i,sub List.mem_cons_self,List.mem_map.mpr
    ⟨j,List.mem_filter.mpr ⟨sub (.tail _ List.mem_cons_self),by simp [ne]⟩,rfl⟩⟩

def check : Plan → Nat → Nat → List (List Nat) → Bool
  | leaf,_,_,S => S.all fun X => S.all fun Y => decide (X.Perm Y)
  | step _ _ _,_,0,_ => false
  | step q no yes,b,h+1,S =>
    let c := if q.length ≤ 2 then 0 else 1
    decide (c ≤ b) &&
      check no (b-c) h (S.filter fun X => !(hit q X)) &&
      check yes (b-c) h (S.filter (hit q))

theorem check_sound {t : Plan} (ok : check t b h S) :
    Tree b h (fun X => X ∈ S) := by
  induction t generalizing b h S with
  | leaf =>
    rw [check] at ok
    exact Tree.leaf fun X Y hx hy =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok X hx) Y hy)
  | step q no yes left right =>
    cases h with
    | zero => simp [check] at ok
    | succ h =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      have l := left ok.1.2
      have r := right ok.2
      refine Tree.ask q (Nat.sub_le _ _) ?_ (l.mono ?_) (r.mono ?_)
      · by_cases le : q.length ≤ 2
        · exact .inl le
        have pay := ok.1.1
        rw [if_neg le] at pay ⊢
        omega
      · rintro X ⟨hx,miss⟩
        refine List.mem_filter.mpr ⟨hx,?_⟩
        cases eq : hit q X with
        | false => rfl
        | true => exact False.elim (miss (hit_iff.mp eq))
      · rintro X ⟨hx,pos⟩
        exact List.mem_filter.mpr ⟨hx,hit_iff.mpr pos⟩

theorem from_plan {t : Plan} (ok : check t b h (candidates n)) :
    Solvable b n 2 h :=
  (check_sound ok).mono (fun _ hx => complete hx)
private def plan10 : Plan :=
  (step [0, 1, 2]
    (step [3, 4]
      (step [5]
        (step [6]
          (step [7] leaf (step [8] leaf leaf))
          (step [7] (step [8] leaf leaf) leaf))
        (step [6, 7] (step [8] leaf leaf) (step [6] leaf leaf)))
      (step [3]
        (step [5, 6] (step [7] (step [8] leaf leaf) leaf) (step [5] leaf leaf))
        (step [4, 5]
          (step [6, 7] (step [8] leaf leaf) (step [6] leaf leaf))
          (step [4] leaf leaf))))
    (step [3, 4, 5]
      (step [0, 6]
        (step [1]
          (step [7] (step [8] leaf leaf) leaf)
          (step [2, 7] (step [8] leaf leaf) (step [2] leaf leaf)))
        (step [1, 2]
          (step [6, 7] (step [8] leaf leaf) (step [6] leaf leaf))
          (step [0] (step [1] leaf leaf) (step [1] leaf leaf))))
      (step [0, 3]
        (step [1] (step [4] leaf leaf) (step [4] leaf leaf))
        (step [0] (step [1] leaf leaf) (step [3] (step [4] leaf leaf) leaf)))))

private def plan13 : Plan :=
  (step [0, 1, 2, 3]
    (step [4, 5]
      (step [6, 7]
        (step [8]
          (step [9]
            (step [10] leaf (step [11] leaf leaf))
            (step [10] (step [11] leaf leaf) leaf))
          (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf)))
        (step [6]
          (step [8, 9]
            (step [10] (step [11] leaf leaf) leaf)
            (step [8] leaf leaf))
          (step [7, 8]
            (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
            (step [7] leaf leaf))))
      (step [4]
        (step [6, 7]
          (step [8, 9]
            (step [10] (step [11] leaf leaf) leaf)
            (step [8] leaf leaf))
          (step [6] leaf leaf))
        (step [5, 6]
          (step [7, 8]
            (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
            (step [7] leaf leaf))
          (step [5] leaf leaf))))
    (step [4, 5, 6, 7]
      (step [0, 8]
        (step [1, 9]
          (step [2]
            (step [10] (step [11] leaf leaf) leaf)
            (step [3, 10] (step [11] leaf leaf) (step [3] leaf leaf)))
          (step [2, 3]
            (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
            (step [1] (step [2] leaf leaf) (step [2] leaf leaf))))
        (step [1, 8]
          (step [2, 3]
            (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
            (step [2] leaf leaf))
          (step [0] (step [1] (step [2] leaf leaf) leaf) (step [1] leaf leaf))))
      (step [0, 1]
        (step [2]
          (step [4, 5] (step [6] leaf leaf) (step [4] leaf leaf))
          (step [4, 5] (step [6] leaf leaf) (step [4] leaf leaf)))
        (step [0]
          (step [4, 5] (step [6] leaf leaf) (step [4] leaf leaf))
          (step [4, 5] (step [6] leaf leaf) (step [4] leaf leaf))))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem ten : Solvable 2 10 2 6 :=
  from_plan (t := plan10) (by decide +kernel)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem thirteen : Solvable 2 13 2 7 :=
  from_plan (t := plan13) (by decide +kernel)

#print axioms ten
#print axioms thirteen
end Witnesses

section LowerBounds

theorem restrict_n (le : m ≤ n) (s : Solvable b n 2 h) : Solvable b m 2 h := by
  apply Tree.mono s
  rintro X ⟨nd,sub,tail⟩
  exact ⟨nd,fun i hi => List.mem_range.mpr
    (Nat.lt_of_lt_of_le (List.mem_range.mp (sub hi)) le),tail⟩

/-- If a negative answer cannot retain n−r+1 items, at least r items
    must be tested, and the positive family must fit within 2^h leaves. -/
private theorem root_count (rn : r ≤ n)
    (short : ¬ Solvable b (n-r+1) 2 h) (s : Solvable b n 2 (h+1)) :
    binom n 2 ≤ binom (n-r) 2 + 2^h := by
  obtain ⟨c,q,cb,_,no,yes⟩ := ask s
  let U := List.range n
  have nu : U.Nodup := List.nodup_range
  have len : U.length = n := List.length_range
  have sizes' := sizes U q
  have neg : Solvable c (avoid U q).length 2 h :=
    (full_iff (nu.sublist (List.filter_sublist ..))).mp (miss no)
  have big : r ≤ (effective U q).length := by
    apply Nat.le_of_not_gt
    intro bad
    exact short (restrict_n (by omega) (neg.weaken cb))
  let p := (effective U q).take r
  have lp : p.length = r := by unfold p; rw [List.length_take,Nat.min_eq_left big]
  have sp : p.Sublist U := (List.take_sublist ..).trans (List.filter_sublist ..)
  have pq : p ⊆ q := (List.take_subset ..).trans effective_sub
  have pos : Solve c h U 2 [p] := by
    apply yes.mono
    intro X hx
    obtain ⟨i,ix,ip⟩ := headValid hx
    exact ⟨tailValid hx,i,ix,pq ip⟩
  have cap := Lower.count_le nu (Tree.forget pos)
  have split := Lower.count_split U 2 [] p
  have av := avoid_len nu (nu.sublist sp) sp.subset
  change binom U.length 2 = binom (avoid U p).length 2 + count U 2 [p] at split
  rw [len,show (avoid U p).length = n-r by omega] at split
  omega

private theorem offset : eta 2 = 0 := by
  have z := (zero_through_eight (by decide : 2 ≤ 8)).2
  rw [show total eta 2 = total eta 1 + eta 2 by rfl] at z
  omega

private theorem base (dn : 2 < n) (s : Solvable 2 n 2 h) : min (n-1) ((n+9)/3) ≤ h := by
  have low := general_lower dn s
  rw [(zero_through_eight (by decide : 2 ≤ 8)).2,offset] at low
  unfold target at low
  omega

theorem eight : ¬ Solvable 2 8 2 5 := by
  intro s
  have neg : ¬ Solvable 2 6 2 4 := by
    intro t
    have := base (by decide) t
    omega
  have cap := root_count (r:=3) (by decide) neg s
  exact (by decide +kernel : ¬ binom 8 2 ≤ binom (8-3) 2 + 2^4) cap

theorem eleven : ¬ Solvable 2 11 2 6 := by
  intro s
  have cap := root_count (r:=4) (by decide) eight s
  exact (by decide +kernel : ¬ binom 11 2 ≤ binom (11-4) 2 + 2^5) cap

#print axioms eight
#print axioms eleven
end LowerBounds

/-- The exceptional set consists of precisely three populations. -/
def cost (n : Nat) := min (n-1) ((n+9)/3) + if n=8 ∨ n=11 ∨ n=14 then 1 else 0

theorem two_iff (dn : 2 < n) : Solvable 2 n 2 h ↔ cost n ≤ h := by
  by_cases tall : 15 ≤ n
  · rw [critical_iff (by decide) (by omega),(zero_through_eight (by decide : 2 ≤ 8)).1]
    unfold target cost
    split <;> omega
  constructor
  · intro s
    have lo := base dn s
    unfold cost
    split
    · rename_i ex
      rcases ex with rfl|rfl|rfl
      · exact Nat.le_of_not_gt (fun lt => eight (s.lift (by omega)))
      · exact Nat.le_of_not_gt (fun lt => eleven (s.lift (by omega)))
      · have := fourteen_iff.mp s
        omega
    · omega
  intro cap
  unfold cost at cap
  by_cases small : n ≤ 7
  · have up := general_upper (by decide) dn
    rw [offset] at up
    exact up.lift (by omega)
  by_cases low : n ≤ 10
  · exact (restrict_n low ten).lift (by split at cap <;> omega)
  by_cases mid : n ≤ 13
  · exact (restrict_n mid thirteen).lift (by split at cap <;> omega)
  have eq : n=14 := by omega
  subst n
  exact fourteen_upper.lift (by split at cap <;> omega)

theorem two_tree_iff (dn : 2 < n) :
    (∃ t : ORTree n, ∀ xs, xs.length=n → xs.count true=2 →
      t.eval xs=xs ∧ tests t xs ≤ h ∧ large t xs ≤ 2) ↔ cost n ≤ h := by
  rw [←solvable_iff_exists_tree,two_iff dn]

#print axioms two_iff
#print axioms two_tree_iff
end HHW.Budget.Equal.TwoTwo
