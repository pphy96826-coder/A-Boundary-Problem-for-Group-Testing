import Budget.MarkedTrace
import Arithmetic

/-!
# A path with simultaneous positive counts

In addition to the disjoint marks, maintain the compressed height and
sample inequalities. We use compression only for numerical bounds.
Every actual step keeps one of the two branches of the original tree.
-/

namespace HHW.Budget.Marked

open Lower (Touch Valid avoid)

variable {a d h r c x y z : Nat} {U q X : List Nat} {R : List (List Nat)}
  {P : List Nat → Prop}

private theorem first (t : Avoid (h+1) P x y z) :
    ∃ q, Avoid h (fun X => P X ∧ ¬ Touch q X) x y z ∧
      Avoid h (fun X => P X ∧ Touch q X)
        (x-1) (y-tick 2 q.length) (z-tick 3 q.length) := by
  cases t with
  | ask q no yes => exact ⟨q, no, yes⟩
  | leaf one few =>
    have empty : ∀ X, ¬ Touch [] X := by simp [Touch]
    exact ⟨[], .leaf (fun X Y hx hy => one X Y hx.1 hy.1)
      (fun X hx => few X hx.1),
      .leaf (fun X Y hx hy => one X Y hx.1 hy.1)
      (fun X hx => False.elim (empty X hx.2))⟩

private theorem choose_pair (w : Well U R) (free : ¬ Touch q R.flatten)
    (big : 2 ≤ (effective U q).length) :
    ∃ a b, Well U ([a,b] :: R) ∧ [a,b] ⊆ q ∧ (effective U q).length ≤ q.length := by
  have all : effective U q ⊆ q :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have sub : effective U q ⊆ U := (List.filter_sublist ..).subset
  have nd : (effective U q).Nodup := w.unique.sublist (List.filter_sublist ..)
  have le := nd.length_le_of_subset all
  cases eq : effective U q with
  | nil => rw [eq] at big; simp at big
  | cons a t =>
    cases t with
    | nil => rw [eq] at big; simp at big
    | cons b t =>
      rw [eq] at all sub nd le
      have aq := all List.mem_cons_self
      have bq := all (.tail _ List.mem_cons_self)
      have ne : a ≠ b := by
        rintro rfl
        exact (List.nodup_cons.mp nd).1 List.mem_cons_self
      refine ⟨a, b, w.insert (sub List.mem_cons_self) (sub (.tail _ List.mem_cons_self))
        ne (fun m => free ⟨_,m,aq⟩) (fun m => free ⟨_,m,bq⟩), ?_, le⟩
      exact List.cons_subset.mpr ⟨aq, List.cons_subset.mpr ⟨bq, List.nil_subset _⟩⟩

private theorem resolve (w : Well U R) (touch : Touch q R.flatten)
    (yes : Avoid h (fun X => Valid U (d+R.length) R X ∧ Touch q X)
      (2*d+R.length-1) (d-tick 2 q.length) (min r d-tick 3 q.length)) :
    ∃ V S, Well V S ∧ V.length+1 = U.length ∧ S.length+1 = R.length ∧
      Avoid h (Valid V (d+S.length) S) (2*d+S.length) d (min r d) := by
  obtain ⟨a, af, aq⟩ := touch
  obtain ⟨p, hp, ap⟩ := List.mem_flatten.mp af
  have front := w.front hp
  have ha := front.on_head ap
  have len : (R.erase p).length+1 = R.length := (List.perm_cons_erase hp).length_eq.symm
  have su : ∀ X, Valid (U.erase a) (d+(R.erase p).length) (R.erase p) X →
      Valid U (d+R.length) R (a :: X) ∧ Touch q (a :: X) := by
    intro X hx
    have v := Lower.Pair.cons_valid hx
      (fun m => w.unique.not_mem_erase (hx.2.1 m)) List.erase_subset ha ap
    refine ⟨⟨v.1, v.2.1, by have := v.2.2.1; omega, ?_⟩, Lower.Pair.touch_cons.mpr (.inl aq)⟩
    exact fun t ht => v.2.2.2 _ ((List.perm_cons_erase hp).subset ht)
  refine ⟨U.erase a, R.erase p, front.tail.erase (front.fresh ap),
    (List.perm_cons_erase ha).length_eq.symm, len, ?_⟩
  exact (yes.fix su).relax (Nat.le_refl _) (by omega) (by omega) (by omega)

private theorem mark (w : Well U R) (free : ¬ Touch q R.flatten)
    (big : 2 ≤ (effective U q).length)
    (extra : d+1 ≤ r → 3 ≤ (effective U q).length)
    (yes : Avoid h (fun X => Valid U (d+1+R.length) R X ∧ Touch q X)
      (2*(d+1)+R.length-1) (d+1-tick 2 q.length) (min r (d+1)-tick 3 q.length)) :
    ∃ S, Well U S ∧ S.length = R.length+1 ∧
      Avoid h (Valid U (d+S.length) S) (2*d+S.length) d (min r d) := by
  obtain ⟨a,b,wa,sub,le⟩ := choose_pair w free big
  have two : tick 2 q.length = 1 := if_pos (by omega)
  have paid : min r (d+1)-tick 3 q.length ≤ min r d := by
    by_cases need : d+1 ≤ r
    · have three : tick 3 q.length = 1 := if_pos (Nat.le_trans (extra need) le)
      omega
    · omega
  refine ⟨[a,b] :: R, wa, rfl, ?_⟩
  rw [List.length_cons]
  apply (yes.relax (Nat.le_refl _) (by omega : 2*(d+1)+R.length-1 ≤ 2*d+(R.length+1))
    (by omega : d+1-tick 2 q.length ≤ d) paid).mono
  rintro X ⟨nd,sx,len,hit⟩
  obtain ⟨i,ix,iq⟩ := hit _ List.mem_cons_self
  exact ⟨⟨nd,sx,by omega,fun p hp => hit _ (.tail _ hp)⟩, i,ix,sub iq⟩

private theorem negative (no : Avoid h (fun X => Valid U (d+R.length) R X ∧ ¬ Touch q X)
    x y z) : Avoid h (Valid (avoid U q) (d+R.length) R) x y z := by
  apply no.mono
  rintro X ⟨nd,sub,len,hit⟩
  refine ⟨⟨nd, fun _ hi => (List.mem_filter.mp (sub hi)).1, len, hit⟩, ?_⟩
  rintro ⟨a,ax,aq⟩
  exact of_decide_eq_true (List.mem_filter.mp (sub ax)).2 aq

/-- In terms of N = |U| − |R| and H = h − |R| these are the inequalities
    N − H ≥ 2 and N + 3d − 2H ≥ c + 4. At residual count zero only the
    unresolved orientations of the pairs remain. -/
private def Room (U : List Nat) (R : List (List Nat)) (d h c : Nat) : Prop :=
  d = 0 ∨ (h+2 ≤ U.length ∧ 2*h+c+4 ≤ U.length+R.length+3*d)

private theorem numbers (top : 3*r ≤ B r + c) (w : Well U R)
    (lt : d+R.length < U.length) (room : Room U R d h c)
    (t : Avoid h (Valid U (d+R.length) R) (2*d+R.length) d (min r d)) :
    2*d + R.length ≤ h ∧ (1 ≤ d → h+2 = U.length → r < d) := by
  obtain ⟨cost, compressed⟩ := w.compress lt t.forget
  unfold Room at room
  constructor
  · by_cases empty : d = 0
    · omega
    have := twice_bad (by omega) (by omega) (of_plain compressed)
    omega
  · intro hd tight
    apply Nat.lt_of_not_ge
    intro small
    have growth := B_growth hd small
    have mark : M (U.length-R.length) d = U.length-R.length-1 :=
      (B_iff hd (by omega)).mpr (by omega)
    exact (M_individual.mp mark).2 _ (by omega) compressed

private theorem force (top : 3*r ≤ B r + c) (w : Well U R)
    (lt : d+R.length < U.length) (room : Room U R d h c)
    (t : Avoid h (Valid U (d+R.length) R) (2*d+R.length) d (min r d)) : False := by
  induction h generalizing U R d with
  | zero =>
    have low := (numbers top w lt room t).1
    have dz : d = 0 := by omega
    have rz : R.length = 0 := by omega
    obtain ⟨X, hx⟩ := w.realize (Nat.le_of_lt lt)
    rw [show 2*d+R.length = 0 by omega, show min r d = 0 by omega] at t
    subst d
    exact t.zero hx
  | succ h ih =>
    obtain ⟨low, edge⟩ := numbers top w lt room t
    have useful : 1 ≤ d + R.length := by
      apply Nat.le_of_not_gt
      intro empty
      obtain ⟨X, hx⟩ := w.realize (Nat.le_of_lt lt)
      rw [show 2*d+R.length = 0 by omega, show min r d = 0 by omega] at t
      have dz : d = 0 := by omega
      subst d
      exact t.zero hx
    obtain ⟨q, no, yes⟩ := first t
    unfold Room at room
    by_cases touch : Touch q R.flatten
    · obtain ⟨V,S,w',lv,ls,u⟩ := resolve w touch yes
      exact ih w' (by omega) (by unfold Room; omega) u
    by_cases takeNo : d = 0 ∨ (effective U q).length ≤ 1 ∨
        ((effective U q).length ≤ 2 ∧ h+4 ≤ U.length)
    · have w' := w.avoid touch
      have := w'.card
      have := sizes U q
      exact ih w' (by omega) (by unfold Room; omega) (negative no)
    cases d with
    | zero => omega
    | succ d =>
      have extra : d+1 ≤ r → 3 ≤ (effective U q).length := by
        intro small
        have := edge (by omega)
        omega
      obtain ⟨S,w',ls,u⟩ := mark w touch (by omega) extra yes
      exact ih w' (by omega) (by unfold Room; omega) u

theorem force_initial {n : Nat} (top : 3*r ≤ B r + c) (lt : d < n)
    (short : h+2 ≤ n) (line : 2*h+c+4 ≤ n+3*d)
    (t : Avoid h (Valid (List.range n) d []) (2*d) d (min r d)) : False := by
  have w : Well (List.range n) [] := ⟨List.nodup_range, by simp, by simp, by simp⟩
  exact force top w (d := d) (by simpa using lt)
    (.inr (by simpa using And.intro short line)) t

end HHW.Budget.Marked
