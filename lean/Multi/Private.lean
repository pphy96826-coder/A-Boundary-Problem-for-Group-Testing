import Multi.Witness
import Multi.Path

/-!
Private positive tests along long paths. We use the last-negative
observation of Hwang, Song and Du and Allemann. The quantity considered
here keeps all tests until only one possible exact input remains.
-/

namespace HHW.Clique.Multi

open Lower
open scoped Classical

variable {n d h i j : Nat} {X Y U q : List Nat}
  {R : List (List Nat)} {Q : List Bool → Prop} {t : ORTree n}

/-- Every defective has a positive pool in which it is the sole hit. -/
def Witnessed (R : List (List Nat)) (X : List Nat) : Prop :=
  ∀ i ∈ X, ∃ q ∈ R, Touch q X ∧ ¬ Touch q (X.erase i)

private theorem Witnessed.extend (w : Witnessed R X)
    {S : List (List Nat)} (sub : R ⊆ S) : Witnessed S X := by
  intro i ix
  obtain ⟨p,pm,a,b⟩ := w i ix
  exact ⟨p,sub pm,a,b⟩

private theorem move_unwitnessed (hx : Valid U d R X) (ix : i ∈ X)
    (ju : j ∈ U) (jx : j ∉ X) (un : Unwitnessed R X i) :
    Valid U d R (j :: X.erase i) := by
  refine ⟨List.nodup_cons.mpr ⟨fun m => jx (List.erase_subset m),hx.1.erase _⟩,?_,
    (List.perm_cons_erase ix).length_eq.symm.trans hx.2.2.1,?_⟩
  · intro k km
    rcases List.mem_cons.mp km with rfl | m
    · exact ju
    · exact hx.2.1 (List.erase_subset m)
  · exact fun p pm => Pair.touch_cons.mpr (.inr (un p pm))

private theorem all_private (hx : Valid U d R X) (one : Solve 0 U d R)
    (good : ∃ j ∈ U, j ∉ X) : Witnessed R X := by
  intro i ix
  obtain ⟨j,ju,jx⟩ := good
  apply Classical.byContradiction
  intro none
  have un : Unwitnessed R X i :=
    fun p pm => Classical.byContradiction (fun m => none ⟨p,pm,hx.2.2.2 p pm,m⟩)
  have hy := move_unwitnessed hx ix ju jx un
  exact jx ((Pair.zero_unique one hx hy).mem_iff.mpr (.head _))

/-- At a test with both outcomes feasible, if only one defective
    set can give a positive answer, its every member already has a
    private witness among the current and earlier positive pools. -/
theorem positive_private (hx : Valid U d (q :: R) X) (one : Solve 0 U d (q :: R))
    (hy : Valid U d R Y) (miss : ¬ Touch q Y) : Witnessed (q :: R) X := by
  apply all_private hx one
  apply Classical.byContradiction
  intro none
  have sub : U ⊆ X :=
    fun j ju => Classical.byContradiction (fun jx => none ⟨j,ju,jx⟩)
  obtain ⟨i,ix,iq⟩ := hx.2.2.2 q (.head _)
  have nd : (i :: Y).Nodup :=
    List.nodup_cons.mpr ⟨fun iy => miss ⟨i,iy,iq⟩,hy.1⟩
  have small := nd.length_le_of_subset (show i :: Y ⊆ X from by
    intro k km
    rcases List.mem_cons.mp km with rfl | m
    · exact ix
    · exact sub (hy.2.1 m))
  rw [List.length_cons,hy.2.2.1,hx.2.2.1] at small
  omega

/-- Positive pools encountered on the specified path. -/
def positives : ORTree n → List Bool → List (List Nat)
  | .leaf .., _ => []
  | .ask p no yes, xs =>
    if poolOr p.items xs then positives yes xs ++ [selected p.items]
    else positives no xs

/-- Depth after truncating at nodes where the input is determined.
    Even predictable tests count if several inputs are still possible. -/
noncomputable def untilKnown : ORTree n → List Nat → Nat → List (List Nat) → Nat
  | .leaf .., _, _, _ => 0
  | .ask p no yes, U, d, R =>
    if Solve 0 U d R then 0 else
      max (untilKnown no (avoid U (selected p.items)) d R)
          (untilKnown yes U d (selected p.items :: R)) + 1

private def Correct (t : ORTree n) (U : List Nat) (d : Nat) (R : List (List Nat)) : Prop :=
  U ⊆ List.range n ∧ ∀ X, Valid U d R X → t.eval (flags n X) = flags n X

private theorem valid_no :
    Valid (avoid U q) d R X ↔ Valid U d R X ∧ ¬ Touch q X := by
  constructor
  · intro hx
    refine ⟨⟨hx.1,fun _ m => (List.mem_filter.mp (hx.2.1 m)).1,hx.2.2⟩,?_⟩
    rintro ⟨a,ax,aq⟩
    exact (of_decide_eq_true (List.mem_filter.mp (hx.2.1 ax)).2) aq
  · rintro ⟨hx,miss⟩
    exact ⟨hx.1,fun a m => List.mem_filter.mpr ⟨hx.2.1 m,
      decide_eq_true (fun aq => miss ⟨a,m,aq⟩)⟩,hx.2.2⟩

private theorem valid_yes :
    Valid U d (q :: R) X ↔ Valid U d R X ∧ Touch q X := by
  constructor
  · intro hx
    exact ⟨⟨hx.1,hx.2.1,hx.2.2.1,fun p pm => hx.2.2.2 p (.tail _ pm)⟩,hx.2.2.2 q (.head _)⟩
  · rintro ⟨hx,hit⟩
    refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
    intro p pm
    rcases List.mem_cons.mp pm with rfl | m
    · exact hit
    · exact hx.2.2.2 p m

variable {p : Pool n} {no yes : ORTree n}

private theorem Correct.negative (c : Correct (.ask p no yes) U d R)
    (hx : Valid (avoid U (selected p.items)) d R X) :
    poolOr p.items (flags n X) ≠ true := by
  obtain ⟨h,m⟩ := valid_no.mp hx
  exact mt (query_true p (List.Subset.trans h.2.1 c.1)).mp m

private theorem Correct.positive (c : Correct (.ask p no yes) U d R)
    (hx : Valid U d (selected p.items :: R) X) :
    poolOr p.items (flags n X) = true :=
  (query_true p (List.Subset.trans hx.2.1 c.1)).mpr (valid_yes.mp hx).2

private theorem Correct.left (c : Correct (.ask p no yes) U d R) :
    Correct no (avoid U (selected p.items)) d R := by
  refine ⟨fun _ m => c.1 (List.mem_filter.mp m).1,?_⟩
  intro X hx
  simpa only [ORTree.eval,if_neg (c.negative hx)] using c.2 X (valid_no.mp hx).1

private theorem Correct.right (c : Correct (.ask p no yes) U d R) :
    Correct yes U d (selected p.items :: R) := by
  refine ⟨c.1,?_⟩
  intro X hx
  simpa only [ORTree.eval,if_pos (c.positive hx)] using c.2 X (valid_yes.mp hx).1

private theorem Correct.solve (c : Correct t U d R) (fit : untilKnown t U d R ≤ h) :
    Solve h U d R := by
  induction t generalizing U R h with
  | leaf ans _ =>
    refine .leaf ?_
    intro X Y hx hy
    have ex : ans = flags n X := c.2 X hx
    have ey : ans = flags n Y := c.2 Y hy
    apply (List.perm_ext_iff_of_nodup hx.1 hy.1).mpr
    intro i
    rw [← flags_iff (List.Subset.trans hx.2.1 c.1),
      ← flags_iff (List.Subset.trans hy.2.1 c.1),← ex,← ey]
  | ask p no yes l r =>
    rw [untilKnown] at fit
    split at fit
    · rename_i one
      exact .leaf (fun _ _ => Pair.zero_unique one)
    cases h with
    | zero => omega
    | succ h =>
      exact .ask (selected p.items)
        ((l (h := h) c.left (by omega)).mono (fun _ => valid_no.mpr))
        ((r (h := h) c.right (by omega)).mono (fun _ => valid_yes.mpr))

private theorem Correct.path (c : Correct t U d R) (pos : 0 < untilKnown t U d R) :
    ∃ X, Valid U d R X ∧ untilKnown t U d R ≤ depth t (flags n X) ∧
      Witnessed (positives t (flags n X) ++ R) X := by
  induction t generalizing U R with
  | leaf => simp [untilKnown] at pos
  | ask p no yes l r =>
    rw [untilKnown] at pos ⊢
    by_cases one : Solve 0 U d R
    · simp [one] at pos
    rw [if_neg one]
    let q := selected p.items
    let a := untilKnown no (avoid U q) d R
    let b := untilKnown yes U d (q :: R)
    by_cases active : 0 < max a b
    · by_cases le : b ≤ a
      · obtain ⟨X,hx,deep,w⟩ := l c.left (show 0 < a by omega)
        refine ⟨X,(valid_no.mp hx).1,?_,?_⟩
        · rw [depth,if_neg (c.negative hx),Nat.max_eq_left le]
          exact Nat.succ_le_succ deep
        · rw [positives,if_neg (c.negative hx)]
          exact w
      · obtain ⟨X,hx,deep,w⟩ := r c.right (show 0 < b by omega)
        refine ⟨X,(valid_yes.mp hx).1,?_,?_⟩
        · rw [depth,if_pos (c.positive hx),Nat.max_eq_right (show a ≤ b by omega)]
          exact Nat.succ_le_succ deep
        · rw [positives,if_pos (c.positive hx),List.append_assoc]
          exact w
    have ln := c.left.solve (h := 0) (show a ≤ 0 by omega)
    have ry := c.right.solve (h := 0) (show b ≤ 0 by omega)
    have exists_no : ∃ Y, Valid (avoid U q) d R Y := by
      apply Classical.byContradiction
      intro none
      apply one
      apply ry.mono
      intro Y hy
      apply valid_yes.mpr
      exact ⟨hy,Classical.byContradiction (fun m => none ⟨Y,valid_no.mpr ⟨hy,m⟩⟩)⟩
    have exists_yes : ∃ X, Valid U d (q :: R) X := by
      apply Classical.byContradiction
      intro none
      apply one
      apply ln.mono
      intro X hx
      exact valid_no.mpr ⟨hx,fun m => none ⟨X,valid_yes.mpr ⟨hx,m⟩⟩⟩
    obtain ⟨Y,hy⟩ := exists_no
    obtain ⟨X,hx⟩ := exists_yes
    have w := positive_private hx ry (valid_no.mp hy).1 (valid_no.mp hy).2
    refine ⟨X,(valid_yes.mp hx).1,?_,?_⟩
    · rw [depth,if_pos (c.positive hx),show max a b = 0 by omega]
      omega
    · rw [positives,if_pos (c.positive hx),List.append_assoc]
      exact w.extend (fun _ m => List.mem_append.mpr (.inr m))

private theorem Correct.pruned (c : Correct t U d R) (pr : t.Pruned Q)
    (rep : ∀ xs, Q xs → ∃ X, Valid U d R X ∧ flags n X = xs) :
    untilKnown t U d R = t.height := by
  induction t generalizing Q U R with
  | leaf => rfl
  | ask p no yes l r =>
    let q := selected p.items
    obtain ⟨⟨xs,hx⟩,⟨ys,hy⟩,pn,py⟩ := pr
    have rn : ∀ xs, Q xs ∧ poolOr p.items xs = false →
        ∃ X, Valid (avoid U q) d R X ∧ flags n X = xs := by
      rintro xs ⟨hx,b⟩
      obtain ⟨X,px,rfl⟩ := rep xs hx
      refine ⟨X,valid_no.mpr ⟨px,?_⟩,rfl⟩
      intro hit
      exact Bool.false_ne_true (b.symm.trans (c.positive (valid_yes.mpr ⟨px,hit⟩)))
    have ry : ∀ xs, Q xs ∧ poolOr p.items xs = true →
        ∃ X, Valid U d (q :: R) X ∧ flags n X = xs := by
      rintro xs ⟨hx,b⟩
      obtain ⟨X,px,rfl⟩ := rep xs hx
      exact ⟨X,valid_yes.mpr ⟨px,
        (query_true p (List.Subset.trans px.2.1 c.1)).mp b⟩,rfl⟩
    obtain ⟨X,nx,_⟩ := rn xs hx
    obtain ⟨Y,yy,_⟩ := ry ys hy
    have two : ¬ Solve 0 U d R := by
      intro one
      have eq := Pair.zero_unique one (valid_no.mp nx).1 (valid_yes.mp yy).1
      obtain ⟨j,jy,jq⟩ := (valid_yes.mp yy).2
      exact (valid_no.mp nx).2 ⟨j,eq.mem_iff.mpr jy,jq⟩
    rw [untilKnown,if_neg two,l c.left pn rn,r c.right py ry,ORTree.height]

/-- A single path in the original tree attains at least the height
    needed up to identification, with every defective privately witnessed.
    In particular this height is at least the optimum. -/
theorem private_path (lt : d < n) (t : ORTree n)
    (some_input : ∃ X, Valid (List.range n) d R X)
    (right : ∀ X, Valid (List.range n) d R X → t.eval (flags n X) = flags n X) :
    ∃ X, Valid (List.range n) d R X ∧
      Solve (depth t (flags n X)) (List.range n) d R ∧
      untilKnown t (List.range n) d R ≤ depth t (flags n X) ∧
      Witnessed (positives t (flags n X) ++ R) X := by
  have c : Correct t (List.range n) d R := ⟨List.Subset.refl _,right⟩
  by_cases p : 0 < untilKnown t (List.range n) d R
  · obtain ⟨X,hx,deep,w⟩ := c.path p
    exact ⟨X,hx,c.solve deep,deep,w⟩
  obtain ⟨X,hx⟩ := some_input
  have good : ∃ j ∈ List.range n, j ∉ X := by
    apply Classical.byContradiction
    intro none
    have sub : List.range n ⊆ X :=
      fun j ju => Classical.byContradiction (fun m => none ⟨j,ju,m⟩)
    have small := List.nodup_range.length_le_of_subset sub
    rw [List.length_range,hx.2.2.1] at small
    omega
  have w := all_private hx (c.solve (h := 0) (by omega)) good
  exact ⟨X,hx,c.solve (by omega),by omega,
    w.extend (fun _ m => List.mem_append.mpr (.inr m))⟩

/-- For a pruned tree the same assertion holds at actual maximum depth. -/
theorem private_deepest (lt : d < n) (t : ORTree n)
    (some_input : ∃ X, Valid (List.range n) d R X)
    (right : ∀ X, Valid (List.range n) d R X → t.eval (flags n X) = flags n X)
    (pruned : t.Pruned Q)
    (rep : ∀ xs, Q xs → ∃ X, Valid (List.range n) d R X ∧ flags n X = xs) :
    ∃ X, Valid (List.range n) d R X ∧ depth t (flags n X) = t.height ∧
      Witnessed (positives t (flags n X) ++ R) X := by
  have c : Correct t (List.range n) d R := ⟨List.Subset.refl _,right⟩
  obtain ⟨X,hx,_,deep,w⟩ := private_path lt t some_input right
  rw [c.pruned pruned rep] at deep
  exact ⟨X,hx,Nat.le_antisymm (depth_le _ _) deep,w⟩

/-- Full exact layer in the concrete Boolean-vector model. Each true
    coordinate along this path has a positive test hitting only it. -/
theorem private_minimax (lt : d < n) (t : ORTree n)
    (right : ∀ xs, xs.length = n → xs.count true = d → t.eval xs = xs) :
    ∃ xs : List Bool, xs.length = n ∧ xs.count true = d ∧ M n d ≤ depth t xs ∧
      ∀ i, xs[i]? = some true → ∃ p ∈ positives t xs, i ∈ p ∧
        ∀ j ∈ p, xs[j]? = some true → j = i := by
  have some_input : ∃ X, Valid (List.range n) d [] X :=
    ⟨List.range d,List.nodup_range,List.range_subset.mpr (Nat.le_of_lt lt),List.length_range,by simp⟩
  have weight : ∀ X, Valid (List.range n) d [] X → (flags n X).count true = d :=
    fun X hx => (flags_weight hx.1 hx.2.1).trans hx.2.2.1
  obtain ⟨X,hx,tr,_,w⟩ := private_path lt t some_input
    (fun X hx => right _ (flags_length _ _) (weight X hx))
  rw [List.append_nil] at w
  refine ⟨flags n X, flags_length _ _,weight X hx,M_le_iff.mpr (toSolvable tr),?_⟩
  intro i ib
  obtain ⟨p,pm,⟨k,kx,kp⟩,miss⟩ := w i ((flags_iff hx.2.1).mp ib)
  have single (j) (jp : j ∈ p) (jx : j ∈ X) : j = i :=
    Classical.byContradiction (fun ne => miss ⟨j,(List.mem_erase_of_ne ne).mpr jx,jp⟩)
  exact ⟨p,pm,(single k kp kx) ▸ kp,fun j jp jb => single j jp ((flags_iff hx.2.1).mp jb)⟩

#print axioms positive_private
#print axioms private_path
#print axioms private_deepest
#print axioms private_minimax

end HHW.Clique.Multi
