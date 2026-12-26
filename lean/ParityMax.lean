import Synchronization

/-!
Maximum separated restrictions of a family of possible defective sets.
The same-parity restriction realizes the maximum in either of two
situations. One is a population with at least one unconstrained label.
The other is a sparse layer of any upward family.
-/

namespace HHW.ParityMax
open Lower Synchronization
open scoped Classical

/-- Number of size-k subsets satisfying a predicate. With a duplicate-free
    universe, each subset is represented once in the order of its labels. -/
noncomputable def size : List Nat → Nat → (List Nat → Prop) → Nat
  | _, 0, A => if A [] then 1 else 0
  | [], _+1, _ => 0
  | a :: U, k+1, A => size U (k+1) A + size U k (fun X => A (a :: X))

/-- Count over all sizes from zero to d. -/
noncomputable def below (U : List Nat) (P : List Nat → Prop) : Nat → Nat
  | 0 => size U 0 P
  | d+1 => below U P d + size U (d+1) P

noncomputable def mass (U : List Nat) (d : Nat) (P : List Nat → Prop) : Nat :=
  ((levels d).map (fun k => size U k P)).sum

variable {a d k : Nat} {U : List Nat} {P A B F : List Nat → Prop}

private theorem size_mono (U : List Nat) (k : Nat)
    (sub : ∀ X : List Nat, X.length = k → A X → B X) : size U k A ≤ size U k B := by
  induction U generalizing k A B with
  | nil =>
    cases k with
    | zero =>
      have := sub [] rfl
      simp only [size]
      split <;> split <;> first | omega | contradiction | exact False.elim (by solve_by_elim)
    | succ => simp [size]
  | cons a U ih =>
    cases k with
    | zero =>
      have := sub [] rfl
      simp only [size]
      split <;> split <;> first | omega | contradiction | exact False.elim (by solve_by_elim)
    | succ k =>
      rw [size,size]
      exact Nat.add_le_add (ih _ sub)
        (ih _ (fun X e => sub (a :: X) (by rw [List.length_cons,e])))

private theorem size_congr (U : List Nat) (k : Nat)
    (eq : ∀ X : List Nat, X.length = k → (A X ↔ B X)) : size U k A = size U k B :=
  Nat.le_antisymm (size_mono U k (fun X e => (eq X e).mp))
    (size_mono U k (fun X e => (eq X e).mpr))

private theorem below_mono (U : List Nat) (d : Nat) (sub : ∀ X, A X → B X) :
    below U A d ≤ below U B d := by
  induction d with
  | zero => exact size_mono U 0 (fun X _ => sub X)
  | succ d ih =>
    rw [below,below]
    exact Nat.add_le_add ih (size_mono U _ (fun X _ => sub X))

private theorem size_partition (U : List Nat) (k : Nat) (P F : List Nat → Prop) :
    size U k (fun X => P X ∧ F X) + size U k (fun X => P X ∧ ¬ F X) = size U k P := by
  induction U generalizing k P F with
  | nil =>
    cases k with
    | zero => by_cases p : P [] <;> by_cases f : F [] <;> simp [size,p,f]
    | succ => simp [size]
  | cons a U ih =>
    cases k with
    | zero => by_cases p : P [] <;> by_cases f : F [] <;> simp [size,p,f]
    | succ k =>
      have left := ih (k+1) P F
      have right := ih k (fun X => P (a :: X)) (fun X => F (a :: X))
      simp only [size]
      omega

private theorem below_partition (U : List Nat) (d : Nat) (P F : List Nat → Prop) :
    below U (fun X => P X ∧ F X) d + below U (fun X => P X ∧ ¬ F X) d = below U P d := by
  induction d with
  | zero => exact size_partition U 0 P F
  | succ d ih =>
    rw [below,below,below]
    have := size_partition U (d+1) P F
    omega

/-- Number of parity-compatible candidates as an ordinary count. -/
theorem below_parity (U : List Nat) (d : Nat) (P : List Nat → Prop) :
    below U (fun X => P X ∧ Parity d X) d = mass U d P := by
  have toRange (k : Nat) (A : List Nat → Prop) :
      below U A k = ((List.range (k+1)).map (fun i => size U i A)).sum := by
    induction k with
    | zero => simp [below,List.range_succ]
    | succ k ih =>
      rw [below,ih,List.range_succ (n := k+1),List.map_append,List.sum_append]
      simp
  rw [toRange,mass,levels]
  generalize List.range (d+1) = l
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.map_cons,List.sum_cons,List.filter_cons]
    by_cases p : k%2 = d%2
    · have eq : size U k (fun X => P X ∧ Parity d X) = size U k P := by
        apply size_congr
        intro X e
        simp [Parity,e,p]
      simp only [beq_iff_eq,if_pos p,List.map_cons,List.sum_cons,eq,ih]
    · have eq : size U k (fun X => P X ∧ Parity d X) = 0 := by
        have none : ∀ U k, size U k (fun _ => False) = 0 := by
          intro V
          induction V with
          | nil => intro i; cases i <;> simp [size]
          | cons a V ig => intro i; cases i <;> simp [size,ig]
        rw [← none U k]
        apply size_congr
        intro X e
        simp [Parity,e,p]
      simp only [beq_iff_eq,if_neg p,eq,Nat.zero_add,ih]

private theorem levels_step (d : Nat) : levels (d+2) = levels d ++ [d+2] := by
  have ne : (d+1)%2 ≠ d%2 := by omega
  unfold levels
  rw [List.range_succ, List.range_succ (n := d+1), Nat.add_mod_right]
  simp [List.filter_append,ne]

private theorem mass_step (U : List Nat) (d : Nat) (P : List Nat → Prop) :
    mass U (d+2) P = mass U d P + size U (d+2) P := by
  simp [mass,levels_step]

/-- The presence of the first item has no effect on feasibility. -/
def Free (a : Nat) (P : List Nat → Prop) : Prop := ∀ X, P (a :: X) ↔ P X

private theorem size_free (free : Free a P) (U : List Nat) (k : Nat) :
    size (a :: U) (k+1) P = size U (k+1) P + size U k P := by
  rw [size]
  exact congrArg (size U (k+1) P + ·) (size_congr U k (fun X _ => free X))

/-- With a free first item, the parity sum counts all feasible
    configurations on the remaining population. -/
theorem mass_free (free : Free a P) (U : List Nat) (d : Nat) :
    mass (a :: U) d P = below U P d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 =>
      rw [mass,show levels 0 = [0] by decide]
      simp [below,size]
    | 1 =>
      rw [mass,show levels 1 = [1] by decide]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.zero_add,
        size_free free,below,Nat.add_comm]
    | k+2 =>
      rw [mass_step,ih k (by omega),size_free free,below,below]
      omega

private theorem below_cons (a : Nat) (U : List Nat) (d : Nat) (A : List Nat → Prop) :
    below (a :: U) A (d+1) = below U A (d+1) + below U (fun X => A (a :: X)) d := by
  induction d with
  | zero => simp [size,below,Nat.add_assoc]
  | succ d ih =>
    rw [below,ih]
    simp only [size,below]
    omega

/-- Separated families meet each two-element fiber over the remaining
    items at most once, so the parity class is extremal. -/
theorem maximum_free (free : Free a P) (sep : Separated F) (U : List Nat) (d : Nat) :
    below (a :: U) (fun X => P X ∧ F X) d ≤ mass (a :: U) d P := by
  rw [mass_free free]
  cases d with
  | zero =>
    simp only [below,size]
    by_cases p : P [] <;> by_cases f : F [] <;> simp [p,f]
  | succ d =>
    rw [below_cons]
    simp only [below]
    have b : below U (fun X => P (a :: X) ∧ F (a :: X)) d ≤
        below U (fun X => P X ∧ ¬ F X) d := by
      apply below_mono
      rintro X ⟨px,fx⟩
      exact ⟨(free X).mp px, fun f => sep f fx (List.subset_cons_of_subset a
        (List.Subset.refl _)) (List.length_cons.symm)⟩
    have c : size U (d+1) (fun X => P X ∧ F X) ≤ size U (d+1) P :=
      size_mono U _ (fun _ _ h => h.1)
    have := below_partition U d P F
    omega

/-- Counting containment edges from a k-layer into its upper shadow.
    Splitting off the first item gives two smaller shadow inequalities
    and one set of edges obtained by adding the first item. -/
theorem shadow (U : List Nat) (k : Nat)
    (extend : ∀ ⦃X Y : List Nat⦄, X ⊆ Y → X.length = k → Y.length = k+1 → A X → B Y) :
    (U.length-k)*size U k A ≤ (k+1)*size U (k+1) B := by
  induction U generalizing k A B with
  | nil => simp
  | cons a U ih =>
    have first := ih k extend
    have cross : size U k A ≤ size U k (fun X => B (a :: X)) :=
      size_mono U k (fun X e => extend (List.subset_cons_of_subset a (List.Subset.refl _)) e
        (by rw [List.length_cons,e]))
    cases k with
    | zero =>
      simp only [size,List.length_cons,Nat.sub_zero,Nat.zero_add,Nat.succ_mul] at *
      omega
    | succ k =>
      have second : (U.length-k)*size U k (fun X => A (a :: X)) ≤
          (k+1)*size U (k+1) (fun X => B (a :: X)) := by
        apply ih
        intro X Y xy ex ey
        exact extend (List.cons_subset.mpr ⟨List.mem_cons_self,List.subset_cons_of_subset a xy⟩)
          (by rw [List.length_cons,ex]) (by rw [List.length_cons,ey])
      have adjust : (U.length-k)*size U (k+1) A ≤
          (U.length-(k+1))*size U (k+1) A + size U (k+1) A := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      simp only [size,List.length_cons,Nat.succ_sub_succ_eq_sub,Nat.mul_add]
      rw [Nat.succ_mul (k+1) (size U (k+1) (fun X => B (a :: X)))]
      omega

private theorem two_levels (up : Upward P) (sep : Separated F)
    (room : 2*k+1 ≤ U.length) :
    size U k (fun X => P X ∧ F X) + size U (k+1) (fun X => P X ∧ F X) ≤
      size U (k+1) P := by
  have b : (U.length-k)*size U k (fun X => P X ∧ F X) ≤
      (k+1)*size U (k+1) (fun X => P X ∧ ¬ F X) := by
    apply shadow
    rintro X Y sub hx hy ⟨p,f⟩
    exact ⟨up sub p,fun fy => sep f fy sub (by omega)⟩
  have c : size U k (fun X => P X ∧ F X) ≤ size U (k+1) (fun X => P X ∧ ¬ F X) :=
    Nat.le_of_mul_le_mul_left
      (Nat.le_trans (Nat.mul_le_mul_right _ (by omega : k+1 ≤ U.length-k)) b) (by omega)
  have := size_partition U (k+1) P F
  omega

/-- Pair each non-parity layer with the next higher layer. As long as
    there are at least as many upward as downward choices, no separated
    family can beat the full parity sum. -/
theorem maximum_sparse (up : Upward P) (sep : Separated F)
    (room : 2*d ≤ U.length+1) :
    below U (fun X => P X ∧ F X) d ≤ mass U d P := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 =>
      rw [mass,show levels 0 = [0] by decide]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,below]
      exact size_mono U _ (fun _ _ h => h.1)
    | 1 =>
      rw [mass,show levels 1 = [1] by decide]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,below]
      exact two_levels (k := 0) up sep (by omega)
    | k+2 =>
      rw [below,below,mass_step,Nat.add_assoc]
      exact Nat.add_le_add (ih k (by omega) (by omega)) (two_levels up sep (by omega))

/-- A characterization of the largest possible number of selected inputs.
    Either a sparse top layer or an unconstrained first item suffices. -/
theorem maximum_iff (U : List Nat) (d r : Nat)
    (hyp : (Upward P ∧ 2*d ≤ U.length+1) ∨
      ∃ a V, U = a :: V ∧ Free a P) :
    mass U d P ≤ r ↔
      ∀ F : List Nat → Prop, Separated F → below U (fun X => P X ∧ F X) d ≤ r := by
  constructor
  · intro bound F sep
    apply Nat.le_trans _ bound
    rcases hyp with ⟨up,room⟩ | ⟨a,V,rfl,free⟩
    · exact maximum_sparse up sep room
    · exact maximum_free free sep V d
  · intro all
    rw [← below_parity]
    exact all _ (parity_separated d)

private theorem meets_cons (a : Nat) (pools : List (List Nat)) (X : List Nat) :
    Meets pools (a :: X) ↔ Meets (pools.filter (fun q => a ∉ q)) X := by
  constructor
  · intro hx q hq
    obtain ⟨q0,m⟩ := List.mem_filter.mp hq
    obtain ⟨i,hi,iq⟩ := hx q q0
    exact ⟨i,(List.mem_cons.mp hi).resolve_left
      (fun e => of_decide_eq_true m (e ▸ iq)),iq⟩
  · intro hx q hq
    by_cases aq : a ∈ q
    · exact ⟨a,List.mem_cons_self,aq⟩
    · obtain ⟨i,hi,iq⟩ := hx q (List.mem_filter.mpr ⟨hq,decide_eq_true aq⟩)
      exact ⟨i,List.Mem.tail _ hi,iq⟩

theorem size_meets (U : List Nat) (k : Nat) (pools : List (List Nat)) :
    size U k (Meets pools) = count U k pools := by
  induction U generalizing k pools with
  | nil =>
    cases k with
    | zero =>
      cases pools <;> simp [size,Meets,Touch]
      exact ⟨_,fun ne => False.elim (ne rfl)⟩
    | succ => simp [size]
  | cons a U ih =>
    cases k with
    | zero =>
      cases pools <;> simp [size,Meets,Touch]
      exact ⟨_,fun ne => False.elim (ne rfl)⟩
    | succ k =>
      rw [size,count_step,ih]
      have eq : (fun X => Meets pools (a :: X)) = Meets (pools.filter (fun q => a ∉ q)) :=
        funext (fun X => propext (meets_cons a pools X))
      rw [eq,ih]

theorem mass_meets (U : List Nat) (d : Nat) (pools : List (List Nat)) :
    mass U d (Meets pools) = total U (levels d) pools := by
  simp only [mass,total,size_meets]

/-- For no prior information, the optimal separated restriction is the
    parity count for every nonempty population and every defect limit. -/
theorem unrestricted {n : Nat} (hn : 0 < n) (d r : Nat) :
    ((levels d).map (binom n)).sum ≤ r ↔
      ∀ F : List Nat → Prop, Separated F → below (List.range n) F d ≤ r := by
  have free : ∃ a V, List.range n = a :: V ∧ Free a (Meets []) := by
    cases n with
    | zero => omega
    | succ n =>
      rw [List.range_succ_eq_map]
      exact ⟨_,_,rfl,fun _ => by simp [Meets]⟩
  have eq (k : Nat) : count (List.range n) k [] = binom n k := by
    change binom (List.range n).length k = binom n k
    rw [List.length_range]
  have t := maximum_iff (List.range n) d r (.inr free)
  rw [mass_meets] at t
  simpa only [total,eq,show Meets [] = (fun _ => True) by
    funext X; simp [Meets],true_and] using t

#print axioms maximum_free
#print axioms maximum_sparse
#print axioms maximum_iff
#print axioms mass_meets
#print axioms unrestricted

end HHW.ParityMax
