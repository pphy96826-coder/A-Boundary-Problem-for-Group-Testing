import Single.Pair

/-! Deleting an item from several known positive pools.
    Each pool containing x is written as x :: A. The smaller input
    need only meet all but at most one distinct A. -/
namespace HHW.Single.Delete
open Lower

variable {x h d : Nat} {X Y U A q S : List Nat} {L F : List (List Nat)}
  {P Q : List Nat → Prop}

theorem touch_append : Touch (A ++ q) X ↔ Touch A X ∨ Touch q X := by
  constructor
  · rintro ⟨i,ix,ip⟩
    rcases List.mem_append.mp ip with a | b
    · exact .inl ⟨i,ix,a⟩
    · exact .inr ⟨i,ix,b⟩
  · rintro (⟨i,ix,ip⟩ | ⟨i,ix,ip⟩)
    · exact ⟨i,ix,List.mem_append.mpr (.inl ip)⟩
    · exact ⟨i,ix,List.mem_append.mpr (.inr ip)⟩

private def adjusted (x : Nat) (A q : List Nat) :=
  if x ∈ q then A ++ q else q

private theorem adjusted_hit :
    Touch (adjusted x A q) X ↔ Touch q X ∨ (x ∈ q ∧ Touch A X) := by
  by_cases hit : x ∈ q <;> simp [adjusted,hit,touch_append,or_comm]

/-- S is the nonempty set of still available locations for an extra
    defective when the smaller input misses A. -/
private structure Available (P Q : List Nat → Prop) (A S : List Nat) : Prop where
  sub : S ⊆ A
  alive : ∃ y, y ∈ S
  keep : ∀ X, P X → ∀ y, y ∈ X → y ∈ A → y ∈ S
  extra : ∀ X, P X → ¬ Touch A X → ∀ y, y ∈ S → Q (y :: X)

private theorem Available.hit (ok : Available P Q A S) (sq : S ⊆ q)
    (hx : P X) (hit : Touch A X) : Touch q X := by
  obtain ⟨i,ix,ia⟩ := hit
  exact ⟨i,ix,sq (ok.keep X hx i ix ia)⟩

private theorem Available.force (ok : Available P Q A S) (sq : S ⊆ q) :
    Available P (fun X => Q X ∧ Touch q X) A S :=
  ⟨ok.sub,ok.alive,ok.keep,fun X hx miss y ys =>
    ⟨ok.extra X hx miss y ys,Pair.touch_cons.mpr (.inl (sq ys))⟩⟩

private theorem unasked (notAll : ¬ S ⊆ q) : ∃ y, y ∈ S ∧ y ∉ q := by
  apply Classical.byContradiction
  intro none
  exact notAll (fun i hi => Classical.byContradiction fun no => none ⟨i,hi,no⟩)

private theorem Available.no {r : List Nat} (ok : Available P Q A S)
    (notAll : ¬ S ⊆ q) (sub : ∀ X, Touch q X → Touch r X) :
    Available (fun X => P X ∧ ¬ Touch r X) (fun X => Q X ∧ ¬ Touch q X) A (avoid S q) := by
  obtain ⟨y,ys,out⟩ := unasked notAll
  refine ⟨fun _ m => ok.sub (in_avoid.mp m).1,⟨y,in_avoid.mpr ⟨ys,out⟩⟩,?_,?_⟩
  · intro X hx i ix ia
    exact in_avoid.mpr ⟨ok.keep X hx.1 i ix ia,fun iq => hx.2 (sub X ⟨i,ix,iq⟩)⟩
  · intro X hx miss i hi
    obtain ⟨is',out'⟩ := in_avoid.mp hi
    exact ⟨ok.extra X hx.1 miss i is',fun hit =>
      (Pair.touch_cons.mp hit).elim out' (fun t => hx.2 (sub X t))⟩

private theorem Available.yes {r : List Nat} (ok : Available P Q A S)
    (back : ∀ X, ¬ Touch A X → Touch r X → Touch q X) :
    Available (fun X => P X ∧ Touch r X) (fun X => Q X ∧ Touch q X) A S :=
  ⟨ok.sub,ok.alive,fun X hx => ok.keep X hx.1,fun X hx miss i hi =>
    ⟨ok.extra X hx.1 miss i hi,Pair.touch_cons.mpr (.inr (back X miss hx.2))⟩⟩

/-- Once a test covers all remaining locations, follow its positive
    branch. On the subsequent tests x represents the predicate Touch A. -/
private theorem delayed (tree : Tree h Q) (outside : x ∉ A)
    (fresh : ∀ X, P X → x ∉ X) (ok : Available P Q A S)
    (fixed : ∀ X, P X → Touch A X → Q (x :: X)) : Tree h P := by
  induction tree generalizing P S with
  | leaf one =>
    apply Tree.leaf
    intro X Y hx hy
    obtain ⟨y,ys⟩ := ok.alive
    have ne : x ≠ y := fun e => outside (e ▸ ok.sub ys)
    by_cases tx : Touch A X
    · by_cases ty : Touch A Y
      · exact (one _ _ (fixed X hx tx) (fixed Y hy ty)).cons_inv
      · have eq := one _ _ (fixed X hx tx) (ok.extra Y hy ty y ys)
        exact False.elim ((List.mem_cons.mp (eq.subset List.mem_cons_self)).elim ne (fresh Y hy))
    · by_cases ty : Touch A Y
      · have eq := one _ _ (fixed Y hy ty) (ok.extra X hx tx y ys)
        exact False.elim ((List.mem_cons.mp (eq.subset List.mem_cons_self)).elim ne (fresh X hx))
      · exact (one _ _ (ok.extra X hx tx y ys) (ok.extra Y hy ty y ys)).cons_inv
  | @ask k Q q no yes ihno ihyes =>
    by_cases sq : S ⊆ q
    · exact pad (ihyes fresh (ok.force sq) (fun X hx hit =>
        ⟨fixed X hx hit,Pair.touch_cons.mpr (.inr (ok.hit sq hx hit))⟩)) (Nat.le_succ _)
    · apply Tree.ask (adjusted x A q)
      · refine ihno (fun X hx => fresh X hx.1)
          (ok.no sq (fun _ hit => adjusted_hit.mpr (.inl hit))) ?_
        intro X hx hit
        refine ⟨fixed X hx.1 hit,?_⟩
        intro t
        apply hx.2
        rw [adjusted_hit]
        exact (Pair.touch_cons.mp t).elim (fun m => .inr ⟨m,hit⟩) Or.inl
      · refine ihyes (fun X hx => fresh X hx.1)
          (ok.yes (fun _ miss t => (adjusted_hit.mp t).resolve_right (fun p => miss p.2))) ?_
        intro X hx hit
        exact ⟨fixed X hx.1 hit,Pair.touch_cons.mpr
          ((adjusted_hit.mp hx.2).elim Or.inr (fun m => .inl m.1))⟩

private def AllExtra (L : List (List Nat)) (P Q : List Nat → Prop) :=
  ∀ X Y j, P X → P Y → (∀ A ∈ L, Touch A X) → j ∈ Y → j ∉ X → Q (j :: X)

private def Ready (L : List (List Nat)) (P Q : List Nat → Prop) :=
  ∀ A ∈ L, ∃ S, Available P Q A S

private def Covered (L : List (List Nat)) (P Q : List Nat → Prop) (q : List Nat) :=
  ∃ A ∈ L, ∃ S, Available P Q A S ∧ S ⊆ q

private theorem last_subset (xq : x ∉ q) (outside : ∀ A ∈ L, x ∉ A)
    (no : Tree 0 (fun X => Q X ∧ ¬ Touch q X))
    (yes : Tree 0 (fun X => Q X ∧ Touch q X))
    (fresh : ∀ X, P X → x ∉ X) (fixed : ∀ X, P X → Q (x :: X))
    (extra : AllExtra L P Q) (ready : Ready L P Q) (free : ¬ Covered L P Q q)
    (hx : P X) (hy : P Y) : Y ⊆ X := by
  have impossible (j : Nat) (ne : x ≠ j) (third : Q (j :: X)) (out : j ∉ q) : False := by
    have same : (x :: X).Perm (j :: X) := by
      by_cases t : Touch q X
      · exact Pair.zero_unique yes ⟨fixed _ hx,Pair.touch_cons.mpr (.inr t)⟩
          ⟨third,Pair.touch_cons.mpr (.inr t)⟩
      · exact Pair.zero_unique no ⟨fixed _ hx,by simp [Pair.touch_cons,xq,t]⟩
          ⟨third,by simp [Pair.touch_cons,out,t]⟩
    exact (List.mem_cons.mp (same.subset List.mem_cons_self)).elim ne (fresh X hx)
  have all (A) (ha : A ∈ L) : Touch A X := by
    obtain ⟨S,ok⟩ := ready A ha
    obtain ⟨i,hi,out⟩ := unasked (show ¬ S ⊆ q from fun sq => free ⟨A,ha,S,ok,sq⟩)
    apply Classical.byContradiction
    intro miss
    exact impossible i (fun e => outside A ha (e ▸ ok.sub hi)) (ok.extra X hx miss i hi) out
  intro j jy
  apply Classical.byContradiction
  intro miss
  have third := extra X Y j hx hy all jy miss
  have ne : x ≠ j := fun e => fresh Y hy (e ▸ jy)
  by_cases jq : j ∈ q
  · have eq := Pair.zero_unique yes ⟨fixed _ hy,Pair.touch_cons.mpr (.inr ⟨j,jy,jq⟩)⟩
      ⟨third,Pair.touch_cons.mpr (.inl jq)⟩
    exact (List.mem_cons.mp (eq.subset List.mem_cons_self)).elim ne (fresh X hx)
  · exact impossible j ne third jq

private theorem save (tree : Tree h Q) (outside : ∀ A ∈ L, x ∉ A)
    (nd : ∀ X, P X → X.Nodup) (fresh : ∀ X, P X → x ∉ X)
    (fixed : ∀ X, P X → Q (x :: X)) (extra : AllExtra L P Q)
    (ready : Ready L P Q) : Tree (h-1) P := by
  induction tree generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => (one _ _ (fixed X hx) (fixed Y hy)).cons_inv)
  | @ask k Q q no yes ihno ihyes =>
    by_cases xq : x ∈ q
    · exact Pair.simulate_a (a := x) yes
        (fun X hx => ⟨fixed X hx,Pair.touch_cons.mpr (.inl xq)⟩)
    by_cases cover : Covered L P Q q
    · obtain ⟨A,ha,S,ok,sq⟩ := cover
      exact delayed yes (outside A ha) fresh (ok.force sq) (fun X hx hit =>
        ⟨fixed X hx,Pair.touch_cons.mpr (.inr (ok.hit sq hx hit))⟩)
    cases k with
    | zero =>
      apply Tree.leaf
      intro X Y hx hy
      apply (List.perm_ext_iff_of_nodup (nd _ hx) (nd _ hy)).mpr
      exact fun _ => ⟨fun m => last_subset xq outside no yes fresh fixed extra ready cover hy hx m,
        fun m => last_subset xq outside no yes fresh fixed extra ready cover hx hy m⟩
    | succ k =>
      apply Tree.ask q
      · refine ihno (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (fun X hx => ⟨fixed X hx.1,fun hit => (Pair.touch_cons.mp hit).elim xq hx.2⟩) ?_ ?_
        · intro X Y j hx hy met jy jx
          exact ⟨extra X Y j hx.1 hy.1 met jy jx,
            fun hit => (Pair.touch_cons.mp hit).elim (fun jq => hy.2 ⟨j,jy,jq⟩) hx.2⟩
        · intro A ha
          obtain ⟨S,ok⟩ := ready A ha
          exact ⟨_,ok.no (fun sq => cover ⟨A,ha,S,ok,sq⟩) (fun _ t => t)⟩
      · refine ihyes (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (fun X hx => ⟨fixed X hx.1,Pair.touch_cons.mpr (.inr hx.2)⟩) ?_ ?_
        · intro X Y j hx hy met jy jx
          exact ⟨extra X Y j hx.1 hy.1 met jy jx,Pair.touch_cons.mpr (.inr hx.2)⟩
        · intro A ha
          obtain ⟨S,ok⟩ := ready A ha
          exact ⟨S,ok.yes (fun _ _ t => t)⟩

/-- If A is missed, every other residual pool must be hit. -/
def ExceptOne (L : List (List Nat)) (X : List Nat) : Prop :=
  ∀ A ∈ L, ¬ Touch A X → ∀ B ∈ L, B ≠ A → Touch B X

private theorem add (X) (hx : Valid (U.erase x) d F X) (i : Nat) (iu : i ∈ U) (miss : i ∉ X)
      (side : ∀ A ∈ L, i = x ∨ i ∈ A ∨ Touch A X) :
      Valid U (d+1) (L.map (List.cons x) ++ F) (i :: X) := by
    refine ⟨List.nodup_cons.mpr ⟨miss,hx.1⟩,
      List.cons_subset.mpr ⟨iu,hx.2.1.trans List.erase_subset⟩,by simp [hx.2.2.1],?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hidden | old
    · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hidden
      rcases side A ha with rfl | ia | hit
      · exact Pair.touch_cons.mpr (.inl List.mem_cons_self)
      · exact Pair.touch_cons.mpr (.inl (.tail _ ia))
      · exact Pair.touch_cons.mpr (.inr (Pair.cons_touch.mpr (.inr hit)))
    · exact Pair.touch_cons.mpr (.inr (hx.2.2.2 p old))

/-- Remove x, save a test and keep the constraints not mentioning x.
    Repetitions in the list of pools have no effect. -/
theorem delete (hu : U.Nodup) (xu : x ∈ U)
    (sub : ∀ A ∈ L, A ⊆ U.erase x) (live : ∀ A ∈ L, ∃ i, i ∈ A)
    (tree : Solve h U (d+1) (L.map (List.cons x) ++ F)) :
    Tree (h-1) (fun X => Valid (U.erase x) d F X ∧ ExceptOne L X) := by
  have outside (A) (ha : A ∈ L) : x ∉ A :=
    fun hit => (hu.mem_erase_iff.mp (sub A ha hit)).1 rfl
  have fresh (X) (hx : Valid (U.erase x) d F X) : x ∉ X :=
    fun m => (hu.mem_erase_iff.mp (hx.2.1 m)).1 rfl
  refine save tree outside (fun _ hx => hx.1.1) (fun _ hx => fresh _ hx.1)
    (fun _ hx => add _ hx.1 x xu (fresh _ hx.1) (fun _ _ => .inl rfl)) ?_ ?_
  · intro X Y j hx hy met jy jx
    exact add X hx.1 j (List.mem_of_mem_erase (hy.1.2.1 jy)) jx
      (fun A ha => .inr (.inr (met A ha)))
  · intro A ha
    refine ⟨A,List.Subset.refl _,live A ha,fun _ _ _ _ m => m,?_⟩
    intro X hx miss y ya
    apply add X hx.1 y (List.mem_of_mem_erase (sub A ha ya)) (fun m => miss ⟨y,m,ya⟩)
    intro B hb
    by_cases eq : B = A
    · exact .inr (.inl (eq ▸ ya))
    · exact .inr (.inr (hx.2 A ha miss B hb eq))

/-- When the smaller instance is nonempty and at least one larger
    item is good, the saving is literal even in truncated arithmetic. -/
theorem positive_budget (hu : U.Nodup) (xu : x ∈ U)
    (sub : ∀ A ∈ L, A ⊆ U.erase x) (live : ∀ A ∈ L, ∃ i, i ∈ A)
    (lt : d+1 < U.length) (hx : Valid (U.erase x) d F X) (met : ExceptOne L X)
    (tree : Solve h U (d+1) (L.map (List.cons x) ++ F)) : 1 ≤ h := by
  have fresh : x ∉ X := fun m => (hu.mem_erase_iff.mp (hx.2.1 m)).1 rfl
  have other : ∃ i ∈ U, i ≠ x ∧ i ∉ X ∧ ∀ A ∈ L, i = x ∨ i ∈ A ∨ Touch A X := by
    by_cases gap : ∃ A ∈ L, ¬ Touch A X
    · obtain ⟨A,ha,miss⟩ := gap
      obtain ⟨i,hi⟩ := live A ha
      obtain ⟨ne,iu⟩ := hu.mem_erase_iff.mp (sub A ha hi)
      refine ⟨i,iu,ne,fun hit => miss ⟨i,hit,hi⟩,?_⟩
      intro B hb
      by_cases eq : B = A
      · exact .inr (.inl (eq ▸ hi))
      · exact .inr (.inr (met A ha miss B hb eq))
    · have free : ∃ i ∈ U, i ∉ x :: X := by
        apply Classical.byContradiction
        intro none
        have inc : U ⊆ x :: X := fun i hi => Classical.byContradiction
          (fun bad => none ⟨i,hi,bad⟩)
        have le := hu.length_le_of_subset inc
        rw [List.length_cons,hx.2.2.1] at le
        omega
      obtain ⟨i,iu,out⟩ := free
      refine ⟨i,iu,fun eq => out (List.mem_cons.mpr (.inl eq)),
        fun hit => out (.tail _ hit),?_⟩
      exact fun A ha => .inr (.inr (Classical.byContradiction fun m => gap ⟨A,ha,m⟩))
  obtain ⟨i,iu,ne,out,side⟩ := other
  by_cases zero : h = 0
  · subst h
    have eq := Pair.zero_unique tree (add X hx x xu fresh (fun _ _ => .inl rfl))
      (add X hx i iu out side)
    exact False.elim ((List.mem_cons.mp (eq.subset List.mem_cons_self)).elim ne.symm fresh)
  · omega

/-- With two incident pools the replacement is their union. -/
theorem two_pools {B : List Nat} (hu : U.Nodup) (xu : x ∈ U)
    (sa : A ⊆ U.erase x) (sb : B ⊆ U.erase x)
    (la : ∃ i, i ∈ A) (lb : ∃ i, i ∈ B)
    (tree : Solve h U (d+1) ((x :: A) :: (x :: B) :: F)) :
    Solve (h-1) (U.erase x) d ((A ++ B) :: F) := by
  have sub (C) (hc : C ∈ [A,B]) : C ⊆ U.erase x := by
    simp at hc
    rcases hc with rfl | rfl <;> assumption
  have live (C) (hc : C ∈ [A,B]) : ∃ i, i ∈ C := by
    simp at hc
    rcases hc with rfl | rfl <;> assumption
  apply Tree.mono (delete (F := F) hu xu sub live tree)
  intro X hx
  refine ⟨⟨hx.1,hx.2.1,hx.2.2.1,fun p hp => hx.2.2.2 p (.tail _ hp)⟩,?_⟩
  intro C hc miss D hd ne
  have one := touch_append.mp (hx.2.2.2 _ List.mem_cons_self)
  simp at hc hd
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · contradiction
  · exact one.resolve_left miss
  · exact one.resolve_right miss
  · contradiction

#print axioms delete
#print axioms positive_budget
#print axioms two_pools

end HHW.Single.Delete
