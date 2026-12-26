import Clique.Exact

/-!
The exact effect of replacing a label by a clique can be calculated in
the original input space, even when the exchange criterion fails.
A prefix of outside queries is followed by an ordinary compressed tree.
At a prefix leaf, the surcharge is the clique size minus one unless
the replaced label is already known to be defective.
-/

namespace HHW.Clique

open Lower

variable {x c h k p : Nat} {C D U X Y Z q : List Nat} {P Q : List Nat → Prop}

/-- The cost rule for leaves of a prefix of outside tests.
    One may always stop and pay p, or stop without paying once x is forced.
    The height index includes all prefix and continuation tests. -/
inductive Schedule (x p : Nat) : Nat → (List Nat → Prop) → Prop where
  | paid {h : Nat} {P : List Nat → Prop} (le : p ≤ h) (finish : Tree (h-p) P) : Schedule x p h P
  | free {h : Nat} {P : List Nat → Prop} (forced : ∀ X, P X → x ∈ X) (finish : Tree h P) : Schedule x p h P
  | ask {h : Nat} {P : List Nat → Prop} (q : List Nat) (away : x ∉ q)
      (no : Schedule x p h (fun X => P X ∧ ¬ Touch q X))
      (yes : Schedule x p h (fun X => P X ∧ Touch q X)) :
      Schedule x p (h+1) P

private theorem grow_tree (t : Tree h P) (le : h ≤ k) : Tree k P := by
  induction k with
  | zero => rwa [show h = 0 by omega] at t
  | succ k ih =>
    by_cases eq : h = k+1
    · rwa [eq] at t
    have tr := ih (by omega)
    exact .ask [] (tr.mono (fun X hx => hx.1)) (tr.mono (fun X hx => hx.1))

theorem Schedule.raise (s : Schedule x p h P) : Schedule x (p+1) (h+1) P := by
  induction s with
  | paid le t => exact .paid (by omega) (grow_tree t (by omega))
  | free all t => exact .free all (grow_tree t (by omega))
  | ask q out _ _ no yes => exact .ask q out no yes

theorem Schedule.reduce (s : Schedule x p h P) (le : k ≤ p) : Schedule x k h P := by
  induction s with
  | paid pay t => exact .paid (by omega) (grow_tree t (by omega))
  | free all t => exact .free all t
  | ask q out _ _ no yes => exact .ask q out no yes

theorem Schedule.cost (s : Schedule x p h P) (good : ∃ X, P X ∧ x ∉ X) : p ≤ h := by
  induction s with
  | paid pay _ => exact pay
  | free all _ =>
    obtain ⟨X,px,out⟩ := good
    exact False.elim (out (all X px))
  | ask q _ _ _ no yes =>
    obtain ⟨X,px,out⟩ := good
    by_cases m : Touch q X
    · exact Nat.le_succ_of_le (yes ⟨X,⟨px,m⟩,out⟩)
    · exact Nat.le_succ_of_le (no ⟨X,⟨px,m⟩,out⟩)

private theorem realize_query (r : Realizes C x c X Y) (clean : Clean x C X)
    (away : x ∉ q) :
    Touch (q.filter (fun i => decide (i ∉ C))) Y ↔ Touch q X := by
  constructor
  · rintro ⟨i, iy, m⟩
    obtain ⟨iq, h⟩ := List.mem_filter.mp m
    rcases (r.2 i).mp iy with ⟨ix, _⟩ | ⟨ic, _⟩
    · exact ⟨i, ix, iq⟩
    · exact False.elim (of_decide_eq_true h ic)
  · rintro ⟨i, ix, iq⟩
    have ne : i ≠ x := fun e => away (e ▸ iq)
    have ic : i ∉ C := fun m => ne (clean.2 i m ix)
    exact ⟨i, (r.2 i).mpr (.inl ⟨ix, ne⟩), List.mem_filter.mpr ⟨iq, decide_eq_true ic⟩⟩

theorem Schedule.realize (s : Schedule x (C.length-1) h P) (nd : C.Nodup)
    (pos : 1 ≤ C.length) (clean : ∀ X, P X → Clean x C X) :
    Tree h (Expanded C x P) := by
  induction s with
  | paid le t =>
    have tr := expanded_upper nd pos clean t
    rwa [Nat.sub_add_cancel le] at tr
  | free all t => exact expanded_free pos clean all t
  | @ask h' R q away _ _ no yes =>
    refine .ask (q.filter (fun i => decide (i ∉ C)))
      ((no (fun X hx => clean X hx.1)).mono ?_)
      ((yes (fun X hx => clean X hx.1)).mono ?_)
    · rintro Y ⟨⟨X, px, c, hc, r⟩, miss⟩
      exact ⟨X, ⟨px, mt (realize_query r (clean X px) away).mpr miss⟩, c, hc, r⟩
    · rintro Y ⟨⟨X, px, c, hc, r⟩, hit⟩
      exact ⟨X, ⟨px, (realize_query r (clean X px) away).mp hit⟩, c, hc, r⟩

/-- With only one expanded answer and at least two clique members,
    every compressed candidate must contain x. -/
private theorem free_at_leaf (t : Tree 0 (Expanded C x P))
    (nd : C.Nodup) (many : 2 ≤ C.length) (clean : ∀ X, P X → Clean x C X) :
    Schedule x (C.length-1) 0 P := by
  obtain ⟨a,b,ha,hb,ne⟩ : ∃ a b, a ∈ C ∧ b ∈ C ∧ a ≠ b := by
    match C with
    | [] => simp at many
    | [_] => simp at many
    | a :: b :: L =>
      exact ⟨a,b,.head _,.tail _ (.head _),
        fun e => (List.nodup_cons.mp nd).1 (e ▸ List.mem_cons_self)⟩
  have all : ∀ X, P X → x ∈ X := by
    intro X px
    have ra := realizes_expand (c := a) nd (clean X px)
    have rb := realizes_expand (c := b) nd (clean X px)
    have perm := Pair.zero_unique t ⟨X,px,a,ha,ra⟩ ⟨X,px,b,hb,rb⟩
    apply (ra.status (clean X px) ha).mp
    exact perm.mem_iff.mpr ((rb.2 a).mpr (.inr ⟨ha,.inl ne⟩))
  refine .free all (.leaf ?_)
  intro X Y px py
  have rx := realizes_expand (c := a) nd (clean X px)
  have ry := realizes_expand (c := a) nd (clean Y py)
  have perm := Pair.zero_unique t ⟨X,px,a,ha,rx⟩ ⟨Y,py,a,ha,ry⟩
  apply (List.perm_ext_iff_of_nodup (clean X px).1 (clean Y py).1).mpr
  intro i
  by_cases ix : i = x
  · subst i
    exact iff_of_true (all X px) (all Y py)
  by_cases ic : i ∈ C
  · exact iff_of_false (fun hx => ix ((clean X px).2 i ic hx))
      (fun hy => ix ((clean Y py).2 i ic hy))
  · have eq := perm.mem_iff (a := i)
    simpa [rx.2, ry.2, ic, ix] using eq

private theorem expose (t : Tree (h+1) P) : ∃ q,
    Tree h (fun X => P X ∧ ¬ Touch q X) ∧ Tree h (fun X => P X ∧ Touch q X) := by
  cases t with
  | leaf one =>
    exact ⟨[], .leaf (fun X Y hx hy => one _ _ hx.1 hy.1),
      .leaf (fun X Y hx hy => one _ _ hx.1 hy.1)⟩
  | ask q no yes => exact ⟨q,no,yes⟩

/-- When the expanded tree first touches the clique, fix a tested member
    defective and skip that test. Recursing on the remaining clique gives
    an outside prefix that can be reused with one more unit of surcharge. -/
theorem schedule_of_expanded (nd : C.Nodup) (pos : 1 ≤ C.length)
    (clean : ∀ X, P X → Clean x C X) (t : Tree h (Expanded C x P)) :
    Schedule x (C.length-1) h P := by
  induction h generalizing C P with
  | zero =>
    by_cases one : C.length = 1
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
      exact .paid (by simp) (single t clean (fun X px c hc Y r => ⟨X,px,c,hc,r⟩))
    exact free_at_leaf t nd (by omega) clean
  | succ h ih =>
    by_cases one : C.length = 1
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp one
      exact .paid (by simp) (single t clean (fun X px c hc Y r => ⟨X,px,c,hc,r⟩))
    obtain ⟨q,no,yes⟩ := expose t
    by_cases hit : Touch q C
    · obtain ⟨a,ac,aq⟩ := hit
      have tr : Tree h (Expanded (C.erase a) x P) := by
        apply Pair.simulate_a (a := a) yes
        rintro Y ⟨X,px,c,hc,r⟩
        exact ⟨⟨X,px,c,List.erase_subset hc,r.restore nd ac (clean X px) hc⟩,
          Pair.touch_cons.mpr (.inl aq)⟩
      have len := List.length_erase_of_mem ac
      have s := ih (nd.erase a) (by omega)
        (fun X px => ⟨(clean X px).1,
          fun i m => (clean X px).2 i (List.erase_subset m)⟩) tr
      rw [show C.length-1 = (C.erase a).length-1 + 1 by omega]
      exact s.raise
    · let p := q.filter (· != x)
      refine .ask p (by simp [p]) (ih nd pos (fun X hx => clean X hx.1) (no.mono ?_))
        (ih nd pos (fun X hx => clean X hx.1) (yes.mono ?_))
      · rintro Y ⟨X,⟨px,miss⟩,c,hc,r⟩
        exact ⟨⟨X,px,c,hc,r⟩, mt (r.outside hit).mp miss⟩
      · rintro Y ⟨X,⟨px,m⟩,c,hc,r⟩
        exact ⟨⟨X,px,c,hc,r⟩, (r.outside hit).mpr m⟩

theorem schedule_iff (nd : C.Nodup) (pos : 1 ≤ C.length)
    (clean : ∀ X, P X → Clean x C X) :
    Tree h (Expanded C x P) ↔ Schedule x (C.length-1) h P :=
  ⟨schedule_of_expanded nd pos clean, fun s => s.realize nd pos clean⟩


/-- A decrease of one unit in surcharge saves one unit of height once
    the bad-x subfamily can already be solved within the lower surcharge.
    At the only delicate height, an outside question leaves too little
    room for any input with x good, so the supplied tree suffices. -/
theorem Schedule.shrink (s : Schedule x (p+1) h P) (le : p+1 ≤ h)
    (bad : Tree p (fun X => P X ∧ x ∈ X)) : Schedule x p (h-1) P := by
  induction s with
  | paid pay t => exact .paid (by omega) (grow_tree t (by omega))
  | free all _ =>
    exact .free all (grow_tree (bad.mono (fun X px => ⟨px, all X px⟩)) (by omega))
  | @ask n R q out no yes down up =>
    by_cases enough : p+1 ≤ n
    · rw [show n+1-1 = n-1+1 by omega]
      refine .ask q out (down enough (bad.mono ?_)) (up enough (bad.mono ?_))
      · exact fun X hx => ⟨hx.1.1, hx.2⟩
      · exact fun X hx => ⟨hx.1.1, hx.2⟩
    · have all : ∀ X, R X → x ∈ X := by
        intro X rx
        apply Classical.byContradiction
        intro miss
        apply enough
        by_cases m : Touch q X
        · exact yes.cost ⟨X,⟨rx,m⟩,miss⟩
        · exact no.cost ⟨X,⟨rx,m⟩,miss⟩
      exact .free all (grow_tree (bad.mono (fun X rx => ⟨rx, all X rx⟩)) (by omega))

theorem schedule_stable (bad : Tree p (fun X => P X ∧ x ∈ X))
    (good : ∃ X, P X ∧ x ∉ X) :
    Schedule x (p+1) (h+1) P ↔ Schedule x p h P := by
  constructor
  · intro s
    exact s.shrink (s.cost good) bad
  · exact Schedule.raise

/-- With at least one good-x input, the optimum grows by exactly one
    for each additional clique member from m = 1 + T(bad-x family)
    onwards. The labels of the two cliques need not match. -/
theorem stabilization (nc : C.Nodup) (nd : D.Nodup) (pos : 1 ≤ C.length)
    (size : D.length = C.length+1)
    (cleanC : ∀ X, P X → Clean x C X) (cleanD : ∀ X, P X → Clean x D X)
    (bad : Tree (C.length-1) (fun X => P X ∧ x ∈ X)) (good : ∃ X, P X ∧ x ∉ X) :
    Tree (h+1) (Expanded D x P) ↔ Tree h (Expanded C x P) := by
  rw [schedule_iff nd (by omega) cleanD, schedule_iff nc pos cleanC,
    show D.length - 1 = C.length - 1 + 1 by omega]
  exact schedule_stable bad good

#print axioms schedule_iff
#print axioms stabilization

end HHW.Clique
