import Multi.Expansion

/-!
If only labels outside all prior positive pools have a nonzero price,
the exact additive overhead is the sum of all their prices as soon as
a good free label is possible. The truncated converse holds even for
empty or degenerate inputs.
-/

namespace HHW.Clique.Multi

open Lower

variable {x h d : Nat} {U X Y Z q J : List Nat} {w : Nat → Nat}
  {K : Nat → List Nat} {P : List Nat → Prop} {R : List (List Nat)}

/-- The full bill obtained when every item is charged. -/
def total (w : Nat → Nat) (U : List Nat) : Nat := bill w [] [] U

theorem total_cons (w : Nat → Nat) (i : Nat) (U : List Nat) :
    total w (i :: U) = w i + total w U := by simp [total,bill]

theorem total_sum (w : Nat → Nat) (U : List Nat) :
    total w U = (U.map w).sum := by
  induction U with
  | nil => rfl
  | cons i U ih => rw [total_cons,ih,List.map_cons,List.sum_cons]

theorem total_zero (empty : ∀ i ∈ U, w i = 0) : total w U = 0 := by
  induction U with
  | nil => rfl
  | cons i U ih =>
    rw [total_cons, empty i (.head _), ih (fun j m => empty j (.tail _ m)), Nat.zero_add]

theorem total_decrement (nd : U.Nodup) (xu : x ∈ U) (pos : 0 < w x) :
    total (lowerPrice w x) U + 1 = total w U := by
  induction U with
  | nil => contradiction
  | cons i U ih =>
    obtain ⟨out,nu⟩ := List.nodup_cons.mp nd
    rw [total_cons,total_cons]
    rcases List.mem_cons.mp xu with rfl | m
    · have fixed : U.map (lowerPrice w x) = U.map w := by
        apply List.map_congr_left
        exact fun j jm => if_neg (fun e : j = x => out (e ▸ jm))
      rw [total_sum,total_sum,fixed,show lowerPrice w x x = w x-1 from if_pos rfl]
      omega
    · have ne : i ≠ x := fun e => out (e.symm ▸ m)
      rw [show lowerPrice w x i = w i from if_neg ne, Nat.add_assoc, ih nu m]

theorem bill_le_total (w : Nat → Nat) (U J X : List Nat) :
    bill w J X U ≤ total w U := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons i U ih =>
    rw [bill,total_cons]
    split <;> omega

theorem missed_discount (xu : x ∈ U) (xx : x ∈ X) (unseen : x ∉ J) :
    bill w J X U + w x ≤ total w U := by
  induction U with
  | nil => contradiction
  | cons i U ih =>
    rw [bill,total_cons]
    rcases List.mem_cons.mp xu with rfl | m
    · rw [if_neg (by simp [unseen,xx])]
      have := bill_le_total w U J X
      omega
    · have := ih m
      split <;> omega

/-- Exchange on every still unpriced coordinate and symmetry of the
    remaining active labels. Only coordinates of positive price matter. -/
structure Free (U : List Nat) (w : Nat → Nat) (P : List Nat → Prop) : Prop where
  closed : ∀ i ∈ U, 0 < w i → Pair.Closed i P
  swap : ∀ i ∈ U, 0 < w i → ∀ j ∈ U, 0 < w j → ∀ X, P X →
    i ∈ X → j ∉ X → P (j :: X.erase i)

/-- A candidate omits a label that may still have to be paid for. -/
def Live (U : List Nat) (w : Nat → Nat) (P : List Nat → Prop) : Prop :=
  ∃ i ∈ U, 0 < w i ∧ ∃ X, P X ∧ i ∉ X

theorem Free.good (f : Free U w P) (live : Live U w P)
    (xu : x ∈ U) (xp : 0 < w x) (nd : ∀ X, P X → X.Nodup) :
    ∃ X, P X ∧ x ∉ X := by
  obtain ⟨i,iu,ip,X,px,out⟩ := live
  by_cases xx : x ∈ X
  · refine ⟨i :: X.erase x, f.swap x xu xp i iu ip X px xx out, ?_⟩
    intro h
    rcases List.mem_cons.mp h with e | m
    · exact out (e ▸ xx)
    · exact (nd X px).not_mem_erase m
  · exact ⟨X,px,xx⟩

theorem Free.decrease (f : Free U w P) (x : Nat) : Free U (lowerPrice w x) P := by
  have keep : ∀ i, 0 < lowerPrice w x i → 0 < w i := by
    intro i
    unfold lowerPrice
    split <;> omega
  exact ⟨fun i iu ip => f.closed i iu (keep i ip),
    fun i iu ip j ju jp => f.swap i iu (keep i ip) j ju (keep j jp)⟩

theorem Free.no (f : Free U w P) (out : ∀ i ∈ U, i ∈ q → w i = 0) :
    Free U w (fun X => P X ∧ ¬ Touch q X) := by
  refine ⟨fun i iu ip => Pair.closed_no (f.closed i iu ip) q, ?_⟩
  intro i iu ip j ju jp X hx ix jx
  refine ⟨f.swap i iu ip j ju jp X hx.1 ix jx, ?_⟩
  rintro ⟨k,km,kq⟩
  rcases List.mem_cons.mp km with rfl | m
  · exact Nat.ne_of_gt jp (out _ ju kq)
  · exact hx.2 ⟨k,List.erase_subset m,kq⟩

theorem Free.yes (f : Free U w P) (out : ∀ i ∈ U, i ∈ q → w i = 0) :
    Free U w (fun X => P X ∧ Touch q X) := by
  have away : ∀ i ∈ U, 0 < w i → i ∉ q := fun i iu ip m => Nat.ne_of_gt ip (out i iu m)
  refine ⟨fun i iu ip => Pair.closed_yes (f.closed i iu ip) (away i iu ip), ?_⟩
  intro i iu ip j ju jp X hx ix jx
  exact ⟨f.swap i iu ip j ju jp X hx.1 ix jx,
    Pair.touch_replace (away i iu ip) hx.2 (List.perm_cons_erase ix) j⟩

private theorem positive_cost (pos : 0 < total w U) : ∃ i ∈ U, 0 < w i := by
  apply Classical.byContradiction
  intro none
  apply Nat.ne_of_gt pos
  apply total_zero
  exact fun i iu => Nat.eq_zero_of_not_pos (fun ip => none ⟨i,iu,ip⟩)

/-- Induction on a plan subtracts the full sum from its height.
    If a subtraction would truncate before an outside question, all
    remaining active labels are forced and exchange gives a leaf. -/
theorem Plan.subtract (t : Plan U w h P) (nu : U.Nodup) (f : Free U w P)
    (nd : ∀ X, P X → X.Nodup) :
    Tree (h - total w U) P ∧ (Live U w P → total w U ≤ h) := by
  induction t with
  | done one forced =>
    refine ⟨.leaf one, ?_⟩
    rintro ⟨i,iu,ip,X,px,out⟩
    exact False.elim (out (forced i iu ip X px))
  | @pay w h P x xu xp _ ih =>
    have eq := total_decrement nu xu xp
    obtain ⟨tr, le⟩ := ih (f.decrease x) nd
    rw [show h+1-total w U = h-total (lowerPrice w x) U by omega]
    refine ⟨tr, ?_⟩
    intro live
    by_cases pos : 0 < total (lowerPrice w x) U
    · obtain ⟨i,iu,ip⟩ := positive_cost pos
      have old : 0 < w i := by unfold lowerPrice at ip; split at ip <;> omega
      have small := le ⟨i,iu,ip,f.good live iu old nd⟩
      omega
    · omega
  | @ask w h P q out _ _ no yes =>
    obtain ⟨l,ln⟩ := no (f.no out) (fun X hx => nd X hx.1)
    obtain ⟨r,rn⟩ := yes (f.yes out) (fun X hx => nd X hx.1)
    have le : Live U w P → total w U ≤ h := by
      rintro ⟨i,iu,ip,X,px,miss⟩
      by_cases touch : Touch q X
      · exact rn ⟨i,iu,ip,X,⟨px,touch⟩,miss⟩
      · exact ln ⟨i,iu,ip,X,⟨px,touch⟩,miss⟩
    refine ⟨?_,fun live => Nat.le_succ_of_le (le live)⟩
    by_cases enough : total w U ≤ h
    · rw [show h+1-total w U = h-total w U+1 by omega]
      exact .ask q l r
    · obtain ⟨i,iu,ip⟩ := positive_cost (show 0 < total w U by omega)
      have all : ∀ X, P X → i ∈ X := by
        intro X px
        exact Classical.byContradiction (fun m => enough (le ⟨i,iu,ip,X,px,m⟩))
      exact .leaf (fun _ _ => Pair.closed_unique (f.closed i iu ip) nd all)

theorem priced_upper (t : Tree h P) (w : Nat → Nat) (U J : List Nat) :
    Priced U w (h + total w U) J P := by
  induction t generalizing J with
  | leaf one => exact .leaf one (fun X _ => by have := bill_le_total w U J X; omega)
  | @ask n _ q _ _ no yes =>
    rw [show n+1+total w U = n+total w U+1 by omega]
    exact .ask q (no _) (yes _)

theorem free_pricing_iff (nu : U.Nodup) (f : Free U w P) (nd : ∀ X, P X → X.Nodup) :
    Priced U w (h + total w U) [] P ↔ Tree h P := by
  constructor
  · intro t
    simpa using ((t.plan nu).subtract nu f nd).1
  · exact fun t => priced_upper t w U []

/-- The familiar positive-pool input model supplies both required
    invariants whenever all priced labels are outside those pools. -/
theorem free_of_pools (out : ∀ i ∈ U, 0 < w i → ∀ q ∈ R, i ∉ q) :
    Free U w (Valid U d R) := by
  refine ⟨fun i iu ip => Pair.valid_closed (out i iu ip), ?_⟩
  intro i iu ip j ju _ X hx ix jx
  have sub : X.erase i ⊆ X := List.erase_subset
  have e := List.perm_cons_erase ix
  refine ⟨List.nodup_cons.mpr ⟨fun m => jx (sub m), hx.1.erase _⟩, ?_,
    e.length_eq.symm.trans hx.2.2.1, ?_⟩
  · intro k km
    rcases List.mem_cons.mp km with rfl | im
    · exact ju
    · exact hx.2.1 (sub im)
  · exact fun q hq => Pair.touch_replace (out i iu ip q hq) (hx.2.2.2 q hq) e j

theorem free_expansion_iff (l : Layout U K w) (f : Free U w P)
    (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ U) :
    Tree (h + total w U) (Expanded U K P) ↔ Tree h P :=
  (expansion_iff l inputs).trans (free_pricing_iff l.ground f (fun X px => (inputs X px).1))

#print axioms Plan.subtract
#print axioms free_pricing_iff
#print axioms free_expansion_iff

end HHW.Clique.Multi
