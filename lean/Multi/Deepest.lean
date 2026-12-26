import Multi.Path

/-!
A deepest path covering every free defective in a pruned tree.
At the last test, an unqueried free item can be good on one of the
two remaining inputs. Interchangeability then forces all unqueried
free items to be good on that input.
-/

namespace HHW.Clique.Multi

open Lower

variable {n d : Nat} {U : List Nat} {w : Nat → Nat}
  {P : List Nat → Prop} {Q : List Bool → Prop} {R : List (List Nat)}

private def Possible (U : List Nat) (w : Nat → Nat) (P : List Nat → Prop) : Prop :=
  ∀ i ∈ U, 0 < w i → ∃ X, P X ∧ i ∉ X

private theorem cover_pruned (t : ORTree n) (f : Free (List.range n) w P)
    (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ List.range n)
    (right : ∀ X, P X → t.eval (flags n X) = flags n X)
    (pruned : t.Pruned Q) (rep : ∀ xs, Q xs → ∃ X, P X ∧ flags n X = xs)
    (some_input : ∃ X, P X) (terminal : t.height = 0 → Possible (List.range n) w P) :
    ∃ X, P X ∧ depth t (flags n X) = t.height ∧
      ∀ i ∈ X, 0 < w i → i ∈ tested t (flags n X) := by
  induction t generalizing w P Q with
  | leaf ans len =>
    obtain ⟨X,hx⟩ := some_input
    refine ⟨X,hx,rfl,?_⟩
    intro i ix ip
    obtain ⟨Y,hy,out⟩ := terminal rfl i ((inputs X hx).2 ix) ip
    have ex : ans = flags n X := right X hx
    have ey : ans = flags n Y := right Y hy
    apply False.elim
    apply out
    rw [← flags_iff (inputs Y hy).2,← ey,ex,flags_iff (inputs X hx).2]
    exact ix
  | ask p no yes l r =>
    let q := selected p.items
    let v := fun i => if i ∈ q then 0 else w i
    have keep : ∀ i, 0 < v i → 0 < w i := by
      intro i
      unfold v
      split <;> omega
    have f' : Free (List.range n) v P :=
      ⟨fun i iu ip => f.closed i iu (keep i ip),
       fun i iu ip j ju jp => f.swap i iu (keep i ip) j ju (keep j jp)⟩
    have zero : ∀ i ∈ List.range n, i ∈ q → v i = 0 := fun _ _ m => if_pos m
    let N := fun X => P X ∧ ¬ Touch q X
    let Y := fun X => P X ∧ Touch q X
    have neg (X) (hx : N X) : poolOr p.items (flags n X) ≠ true :=
      mt (query_true p (inputs X hx.1).2).mp hx.2
    have pos (X) (hx : Y X) : poolOr p.items (flags n X) = true :=
      (query_true p (inputs X hx.1).2).mpr hx.2
    obtain ⟨⟨xs,hx⟩,⟨ys,hy⟩,pn,py⟩ := pruned
    have rn : ∀ xs, Q xs ∧ poolOr p.items xs = false → ∃ X, N X ∧ flags n X = xs := by
      rintro xs ⟨hx,b⟩
      obtain ⟨X,px,rfl⟩ := rep xs hx
      exact ⟨X,⟨px,fun h => Bool.false_ne_true (b.symm.trans (pos X ⟨px,h⟩))⟩,rfl⟩
    have ry : ∀ xs, Q xs ∧ poolOr p.items xs = true → ∃ X, Y X ∧ flags n X = xs := by
      rintro xs ⟨hx,b⟩
      obtain ⟨X,px,rfl⟩ := rep xs hx
      exact ⟨X,⟨px,(query_true p (inputs X px).2).mp b⟩,rfl⟩
    obtain ⟨A,na,_⟩ := rn xs hx
    obtain ⟨B,yb,_⟩ := ry ys hy
    have left := l (f'.no zero) (fun X h => inputs X h.1)
      (fun X h => by simpa only [ORTree.eval,if_neg (neg X h)] using right X h.1)
      pn rn ⟨A,na⟩
    have right' := r (f'.yes zero) (fun X h => inputs X h.1)
      (fun X h => by simpa only [ORTree.eval,if_pos (pos X h)] using right X h.1)
      py ry ⟨B,yb⟩
    have choose :
        (yes.height ≤ no.height ∧ (no.height = 0 → Possible (List.range n) v N)) ∨
        (no.height ≤ yes.height ∧ (yes.height = 0 → Possible (List.range n) v Y)) := by
      by_cases tall : 0 < max no.height yes.height
      · by_cases le : yes.height ≤ no.height
        · exact .inl ⟨le,fun z => by omega⟩
        · exact .inr ⟨by omega,fun z => by omega⟩
      by_cases active : ∃ i ∈ List.range n, 0 < v i
      · obtain ⟨i,iu,ip⟩ := active
        have some_good : ∃ X, P X ∧ i ∉ X := by
          apply Classical.byContradiction
          intro none
          have all : ∀ X, P X → i ∈ X :=
            fun X px => Classical.byContradiction (fun m => none ⟨X,px,m⟩)
          have eq := Pair.closed_unique (f'.closed i iu ip)
            (fun X px => (inputs X px).1) all na.1 yb.1
          obtain ⟨j,jb,jq⟩ := yb.2
          exact na.2 ⟨j,eq.mem_iff.mpr jb,jq⟩
        obtain ⟨X,px,out⟩ := some_good
        by_cases h : Touch q X
        · have live : Live (List.range n) v Y := ⟨i,iu,ip,X,⟨px,h⟩,out⟩
          exact .inr ⟨by omega,fun _ _ ju jp =>
            (f'.yes zero).good live ju jp (fun Z hz => (inputs Z hz.1).1)⟩
        · have live : Live (List.range n) v N := ⟨i,iu,ip,X,⟨px,h⟩,out⟩
          exact .inl ⟨by omega,fun _ _ ju jp =>
            (f'.no zero).good live ju jp (fun Z hz => (inputs Z hz.1).1)⟩
      · exact .inl ⟨by omega,fun _ i iu ip => False.elim (active ⟨i,iu,ip⟩)⟩
    have lift (X S : List Nat) (cov : ∀ i ∈ X, 0 < v i → i ∈ S) :
        ∀ i ∈ X, 0 < w i → i ∈ S ++ q := by
      intro i ix ip
      apply List.mem_append.mpr
      by_cases iq : i ∈ q
      · exact .inr iq
      · exact .inl (cov i ix (by simpa [v,iq] using ip))
    rcases choose with ⟨le,ok⟩ | ⟨le,ok⟩
    · obtain ⟨X,nx,e,cov⟩ := left ok
      refine ⟨X,nx.1,?_,?_⟩
      · rw [depth,if_neg (neg X nx),e,ORTree.height,Nat.max_eq_left le]
      · rw [tested,if_neg (neg X nx)]
        exact lift _ _ cov
    · obtain ⟨X,yx,e,cov⟩ := right' ok
      refine ⟨X,yx.1,?_,?_⟩
      · rw [depth,if_pos (pos X yx),e,ORTree.height,Nat.max_eq_right le]
      · rw [tested,if_pos (pos X yx)]
        exact lift _ _ cov


private theorem possible_free (lt : d < U.length)
    (nd : U.Nodup) (some_input : ∃ X, Valid U d R X)
    (unused : ∀ i ∈ U, 0 < w i → ∀ q ∈ R, i ∉ q) :
    Possible U w (Valid U d R) := by
  intro i iu ip
  obtain ⟨X,hx⟩ := some_input
  by_cases ix : i ∈ X
  · have exists_good : ∃ j ∈ U, j ∉ X := by
      apply Classical.byContradiction
      intro none
      have sub : U ⊆ X := fun j ju => Classical.byContradiction (fun m => none ⟨j,ju,m⟩)
      exact Nat.not_le_of_gt lt (Nat.le_trans (nd.length_le_of_subset sub) (Nat.le_of_eq hx.2.2.1))
    obtain ⟨j,ju,jx⟩ := exists_good
    have sub : X.erase i ⊆ X := List.erase_subset
    have e := List.perm_cons_erase ix
    refine ⟨j :: X.erase i,⟨List.nodup_cons.mpr ⟨fun m => jx (sub m),hx.1.erase _⟩,?_,
      e.length_eq.symm.trans hx.2.2.1,?_⟩,?_⟩
    · intro k km
      rcases List.mem_cons.mp km with rfl | m
      · exact ju
      · exact hx.2.1 (sub m)
    · exact fun q hq => Pair.touch_replace (unused i iu ip q hq) (hx.2.2.2 q hq) e j
    · intro m
      rcases List.mem_cons.mp m with eq | im
      · exact jx (eq ▸ ix)
      · exact hx.1.not_mem_erase im
  · exact ⟨X,hx,ix⟩

/-- With positive pools, every pruned correct tree has a path attaining
    its actual height and testing each defective outside the prior pools.
    The pruning witnesses must belong to the same candidate family. -/
theorem deepest_path (lt : d < n) (t : ORTree n)
    (some_input : ∃ X, Valid (List.range n) d R X)
    (right : ∀ X, Valid (List.range n) d R X → t.eval (flags n X) = flags n X)
    (pruned : t.Pruned Q)
    (rep : ∀ xs, Q xs → ∃ X, Valid (List.range n) d R X ∧ flags n X = xs) :
    ∃ X, Valid (List.range n) d R X ∧ depth t (flags n X) = t.height ∧
      Covers R X (tested t (flags n X)) := by
  classical
  let w := fun i => if ∀ q ∈ R, i ∉ q then 1 else 0
  have unused : ∀ i ∈ List.range n, 0 < w i → ∀ q ∈ R, i ∉ q := by
    intro i _ pos
    unfold w at pos
    split at pos
    · assumption
    · omega
  obtain ⟨X,hx,e,cov⟩ := cover_pruned t (free_of_pools unused)
    (fun X h => ⟨h.1,h.2.1⟩) right pruned rep some_input
    (fun _ => possible_free (by simpa using lt) List.nodup_range some_input unused)
  exact ⟨X,hx,e,fun i ix out => cov i ix (by unfold w; rw [if_pos out]; exact Nat.zero_lt_one)⟩

private theorem represent {xs : List Bool} (len : xs.length = n) (count : xs.count true = d) :
    ∃ X, Valid (List.range n) d [] X ∧ flags n X = xs := by
  have sub : selected xs ⊆ List.range n := by
    intro i m
    obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp (selected_iff.mp m)
    exact List.mem_range.mpr (len ▸ l)
  have nd : (selected xs).Nodup := List.Pairwise.filter _ List.nodup_range
  have e : flags n (selected xs) = xs := by
    apply List.ext_getElem?
    intro i
    have iff := (flags_iff (i := i) sub).trans selected_iff
    by_cases lt : i < n
    · have a : i < (flags n (selected xs)).length := by simpa [flags_length] using lt
      have b : i < xs.length := by simpa [len] using lt
      rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem b] at iff ⊢
      exact congrArg some (Bool.eq_iff_iff.mpr (by simpa only [Option.some.injEq] using iff))
    · rw [List.getElem?_eq_none (by rw [flags_length]; omega),
          List.getElem?_eq_none (by omega)]
  have wt := flags_weight nd sub
  rw [e,count] at wt
  exact ⟨selected xs,⟨nd,sub,wt.symm,by simp⟩,e⟩

/-- Full exact layer in the concrete Boolean-vector model. -/
theorem deepest_cover (lt : d < n) (t : ORTree n)
    (right : ∀ xs, xs.length = n → xs.count true = d → t.eval xs = xs)
    (pruned : t.Pruned (fun xs => xs.length = n ∧ xs.count true = d)) :
    ∃ xs : List Bool, xs.length = n ∧ xs.count true = d ∧ depth t xs = t.height ∧
      ∀ i, xs[i]? = some true → i ∈ tested t xs := by
  have some_input : ∃ X, Valid (List.range n) d [] X :=
    ⟨List.range d,List.nodup_range,List.range_subset.mpr (Nat.le_of_lt lt),List.length_range,by simp⟩
  have weight : ∀ X, Valid (List.range n) d [] X → (flags n X).count true = d :=
    fun X hx => (flags_weight hx.1 hx.2.1).trans hx.2.2.1
  obtain ⟨X,hx,e,cov⟩ := deepest_path lt t some_input
    (fun X hx => right _ (flags_length _ _) (weight X hx)) pruned
    (fun _ h => represent h.1 h.2)
  refine ⟨flags n X,flags_length _ _,weight X hx,e,?_⟩
  exact fun i m => cov i ((flags_iff hx.2.1).mp m) (by simp)

#print axioms deepest_path
#print axioms deepest_cover

end HHW.Clique.Multi
