import Multi.Free
import Arithmetic
import Lower.Reverse

/-!
A long path covering all defectives. This is a statement about each
particular OR tree, not just the existence of an optimal tree.
-/

namespace HHW.Clique.Multi

open Lower

variable {n d h i : Nat} {w : Nat → Nat} {X Y J : List Nat}
  {P : List Nat → Prop} {R : List (List Nat)}

/-- Convert an input predicate on labels to the Boolean-vector model. -/
def flags (n : Nat) (X : List Nat) : List Bool :=
  (List.range n).map (fun i => decide (i ∈ X))

def selected (xs : List Bool) : List Nat :=
  (List.range xs.length).filter (fun i => decide (xs[i]? = some true))

theorem selected_iff {xs : List Bool} : i ∈ selected xs ↔ xs[i]? = some true := by
  constructor
  · exact fun h => of_decide_eq_true (List.mem_filter.mp h).2
  · intro eq
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp eq
    exact List.mem_filter.mpr ⟨List.mem_range.mpr lt,decide_eq_true eq⟩

theorem flags_iff (sub : X ⊆ List.range n) : (flags n X)[i]? = some true ↔ i ∈ X := by
  rw [flags,List.getElem?_map]
  by_cases lt : i < n
  · simp [List.getElem?_range lt]
  · have out : i ∉ X := fun m => lt (List.mem_range.mp (sub m))
    rw [List.getElem?_eq_none (by simp; omega)]
    simp [out]

theorem flags_length (n : Nat) (X : List Nat) : (flags n X).length = n := by
  simp [flags]

theorem flags_weight (nd : X.Nodup) (sub : X ⊆ List.range n) :
    (flags n X).count true = X.length := by
  let A := (List.range n).filter (fun i => decide (i ∈ X))
  have na : A.Nodup := List.Pairwise.filter _ List.nodup_range
  have e : A.Perm X := by
    apply (List.perm_ext_iff_of_nodup na nd).mpr
    exact fun i => ⟨fun m => of_decide_eq_true (List.mem_filter.mp m).2,
      fun ix => List.mem_filter.mpr ⟨sub ix,decide_eq_true ix⟩⟩
  rw [flags,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  simpa [A,Function.comp_def] using e.length_eq

theorem query_true (p : Pool n) (sub : X ⊆ List.range n) :
    poolOr p.items (flags n X) = true ↔ Touch (selected p.items) X := by
  rw [poolOr_eq_true_iff]
  constructor
  · rintro ⟨i,m,e⟩
    exact ⟨i,(flags_iff sub).mp e,selected_iff.mpr m⟩
  · rintro ⟨i,ix,im⟩
    exact ⟨i,selected_iff.mp im,(flags_iff sub).mpr ix⟩

/-- The actual path length of one input, ignoring unreachable branches. -/
def depth : ORTree n → List Bool → Nat
  | .leaf .., _ => 0
  | .ask q no yes, xs =>
    (if poolOr q.items xs then depth yes xs else depth no xs) + 1

/-- The union of all queried labels along an input path, represented by
    concatenation. Membership is unaffected by order or repetitions. -/
def tested : ORTree n → List Bool → List Nat
  | .leaf .., _ => []
  | .ask q no yes, xs =>
    (if poolOr q.items xs then tested yes xs else tested no xs) ++ selected q.items

theorem depth_le (t : ORTree n) (xs : List Bool) : depth t xs ≤ t.height := by
  induction t with
  | leaf => exact Nat.le_refl _
  | ask q no yes l r => rw [depth,ORTree.height]; split <;> omega

/-- A direct pathwise upper bound on a concrete tree gives a weighted
    certificate. Empty branches are pruned if they exceed that bound. -/
theorem concrete_priced (t : ORTree n) (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ List.range n)
    (right : ∀ X, P X → t.eval (flags n X) = flags n X)
    (fit : ∀ X, P X → depth t (flags n X) +
      bill w (tested t (flags n X) ++ J) X (List.range n) ≤ h) :
    Priced (List.range n) w h J P := by
  induction t generalizing J P h with
  | leaf answer len =>
    refine .leaf ?_ ?_
    · intro X Y px py
      obtain ⟨nx,sx⟩ := inputs X px
      obtain ⟨ny,sy⟩ := inputs Y py
      have ex : answer = flags n X := right X px
      have ey : answer = flags n Y := right Y py
      apply (List.perm_ext_iff_of_nodup nx ny).mpr
      intro i
      rw [← flags_iff sx, ← flags_iff sy, ← ex, ← ey]
    · exact fun X px => by simpa [depth,tested] using fit X px
  | ask q no yes l r =>
    cases h with
    | zero =>
      have none : ∀ X, P X → False := by
        intro X px
        have := fit X px
        rw [depth] at this
        omega
      exact .leaf (fun X _ px _ => False.elim (none X px))
        (fun X px => False.elim (none X px))
    | succ h =>
      refine .ask (selected q.items) (l (fun X hx => inputs X hx.1) ?_ ?_)
        (r (fun X hx => inputs X hx.1) ?_ ?_)
      · rintro X ⟨px,miss⟩
        have neg := mt (query_true q (inputs X px).2).mp miss
        simpa only [ORTree.eval,if_neg neg] using right X px
      · rintro X ⟨px,miss⟩
        have neg := mt (query_true q (inputs X px).2).mp miss
        have le := fit X px
        simp only [depth,tested,if_neg neg,List.append_assoc] at le
        omega
      · rintro X ⟨px,hit⟩
        have pos := (query_true q (inputs X px).2).mpr hit
        simpa only [ORTree.eval,if_pos pos] using right X px
      · rintro X ⟨px,hit⟩
        have pos := (query_true q (inputs X px).2).mpr hit
        have le := fit X px
        simp only [depth,tested,if_pos pos,List.append_assoc] at le
        omega

/-- Free defective labels are those not already in a prescribed pool. -/
def Covers (R : List (List Nat)) (X A : List Nat) : Prop :=
  ∀ i ∈ X, (∀ q ∈ R, i ∉ q) → i ∈ A

/-- It suffices to bound the depths of paths covering every free
    defective. Some different tree then achieves that depth on all
    feasible inputs. The price used below equals the whole tree height,
    so missing even one free defective pays for any excess path length. -/
theorem restrict_depth (t : ORTree n)
    (right : ∀ X, Valid (List.range n) d R X → t.eval (flags n X) = flags n X)
    (fit : ∀ X, Valid (List.range n) d R X → Covers R X (tested t (flags n X)) →
      depth t (flags n X) ≤ h) :
    Solve h (List.range n) d R := by
  classical
  let v := fun i => if ∀ q ∈ R, i ∉ q then t.height else 0
  have free : Free (List.range n) v (Valid (List.range n) d R) := by
    apply free_of_pools
    intro i _ pos
    unfold v at pos
    split at pos
    · assumption
    · omega
  apply (free_pricing_iff List.nodup_range free (fun X hx => hx.1)).mp
  apply concrete_priced t (fun X hx => ⟨hx.1,hx.2.1⟩) right
  intro X hx
  rw [List.append_nil]
  by_cases cov : Covers R X (tested t (flags n X))
  · exact Nat.add_le_add (fit X hx cov) (bill_le_total _ _ _ _)
  · simp only [Covers,Classical.not_forall] at cov
    obtain ⟨i,ix,unused,miss⟩ := cov
    have discount := missed_discount (w := v) (hx.2.1 ix) ix miss
    have price : v i = t.height := if_pos unused
    have := depth_le t (flags n X)
    omega

theorem long_path (t : ORTree n)
    (right : ∀ X, Valid (List.range n) d R X → t.eval (flags n X) = flags n X)
    (hard : ¬ Solve h (List.range n) d R) :
    ∃ X, Valid (List.range n) d R X ∧ Covers R X (tested t (flags n X)) ∧
      h < depth t (flags n X) := by
  apply Classical.byContradiction
  intro none
  apply hard
  apply restrict_depth t right
  exact fun X hx cov => Nat.le_of_not_gt (fun lt => none ⟨X,hx,cov,lt⟩)

private theorem positive (hd : 1 ≤ d) (lt : d < n) : 0 < M n d := by
  apply Nat.lt_of_not_ge
  intro small
  have t := ofSolvable (M_le_iff.mp small)
  have sub := List.range_subset.mpr (Nat.le_of_lt lt)
  have nd := List.nodup_range (n := d)
  have outside : d ∉ List.range d := by simp
  have inside : 0 ∈ List.range d := List.mem_range.mpr hd
  have a : Valid (List.range n) d [] (List.range d) :=
    ⟨nd,sub,List.length_range,by simp⟩
  have b : Valid (List.range n) d [] (d :: (List.range d).erase 0) := by
    refine ⟨List.nodup_cons.mpr ⟨fun m => outside (List.erase_subset m),nd.erase _⟩,
      ?_,(List.perm_cons_erase inside).length_eq.symm.trans List.length_range,by simp⟩
    intro i m
    rcases List.mem_cons.mp m with eq | im
    · exact eq.symm ▸ List.mem_range.mpr lt
    · exact sub (List.erase_subset im)
  exact outside ((Pair.zero_unique t a b).mem_iff.mpr (.head _))

/-- Every correct concrete tree has a path of length at least M(n,d)
    on which every defective item occurs in at least one queried pool. -/
theorem covered_minimax (hd : 1 ≤ d) (lt : d < n) (t : ORTree n)
    (right : ∀ xs, xs.length = n → xs.count true = d → t.eval xs = xs) :
    ∃ xs : List Bool, xs.length = n ∧ xs.count true = d ∧ M n d ≤ depth t xs ∧
      ∀ i, xs[i]? = some true → i ∈ tested t xs := by
  have pos := positive hd lt
  have hard : ¬ Solve (M n d - 1) (List.range n) d [] :=
    fun tr => (minimax n d).2 _ (by omega) (toSolvable tr)
  have weight : ∀ X, Valid (List.range n) d [] X → (flags n X).count true = d :=
    fun X hx => (flags_weight hx.1 hx.2.1).trans hx.2.2.1
  obtain ⟨X,hx,cov,high⟩ := long_path t
    (fun X hx => right _ (flags_length _ _) (weight X hx)) hard
  refine ⟨flags n X, flags_length _ _,weight X hx,by omega,?_⟩
  exact fun i m => cov i ((flags_iff hx.2.1).mp m) (by simp)

#print axioms restrict_depth
#print axioms long_path
#print axioms covered_minimax

end HHW.Clique.Multi
