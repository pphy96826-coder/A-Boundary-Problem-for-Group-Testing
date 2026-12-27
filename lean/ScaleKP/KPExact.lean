import Scale43.KCharged

/-!
The parity sum can be assigned to the triple polynomial before bounding
its coefficients. The external factor must then count exact layers.
This file derives the exact-layer identities from their parity forms and
gives the exterior injection directly at each exact cardinality.
-/

namespace HHW.Scale.Weighted.Level
open HHW.Lower HHW.Synchronization

variable {U q : List Nat} {R : Pools} {a b c x y z : Nat}

/-- Exact counts for the exterior, with no parity summation. -/
def C (U : List Nat) (R : Pools) : SeqN := fun d => count U d R

/-- Coefficients of 1 + x² + x⁴ + ... . -/
def even : SeqN
  | 0 => 1
  | 1 => 0
  | n+2 => even n

theorem even_more (f : SeqN) (d : Nat) :
    conv even f (d+2) = conv even f d + f (d+2) := by
  rw [conv,conv]
  change 1 * f (d+2) + (0 * f (d+1) + conv even f d) = _
  simp [Nat.add_comm]

/-- Two-step differencing inverts summation over equal-parity layers. -/
theorem cancel_even {f g : SeqN} (e : conv even f = conv even g) : f = g := by
  funext d
  have t := congrFun e d
  match d with
  | 0 => simpa [conv,even] using t
  | 1 => simpa [conv,even] using t
  | i+2 =>
    rw [even_more,even_more,e] at t
    exact Nat.add_left_cancel t

theorem even_C (U : List Nat) (R : Pools) : conv even (C U R) = F U R := by
  funext d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp [conv,even,C,F,Components.joint,total,show levels 0 = [0] by decide]
    | 1 => simp [conv,even,C,F,Components.joint,total,show levels 1 = [1] by decide]
    | i+2 =>
      have next : levels (i+2) = levels i ++ [i+2] := by
        have ne : (i+1)%2 ≠ i%2 := by omega
        unfold levels
        rw [List.range_succ,List.range_succ (n := i+1),Nat.add_mod_right]
        simp [List.filter_append, ne]
      rw [even_more,ih i (by omega)]
      simp [C,F,Components.joint,total,next]

theorem C_split (U : List Nat) (R : Pools) (q : List Nat) :
    C U R = fun d => C (avoid U q) R d + C U (q :: R) d :=
  funext (fun d => count_split U d R q)

theorem C_free (nd : (c :: U).Nodup) (sep : Apart [c] R) :
    C (c :: U) R = fun d => C U R d + X (C U R) d := by
  apply cancel_even
  rw [conv_add_r,conv_X_r,even_C,even_C,F_free nd sep]

theorem C_single (nd : (a :: b :: c :: U).Nodup) (sep : Apart [a,b,c] (q :: R)) :
    C (a :: b :: c :: U) ((a :: q) :: [a,b,c] :: R) =
      fun d => A (C U (q :: R)) d + Hit (C (avoid U q) R) d := by
  apply cancel_even
  rw [conv_add_r,conv_A_r,even_C,even_C,F_single nd sep]
  unfold Hit
  simp only [conv_add_r,conv_mul_r,conv_X_r,even_C]

theorem C_pair (nd : (a :: b :: c :: U).Nodup) (sep : Apart [a,b,c] R) :
    C (a :: b :: c :: U) ([a,b] :: [a,b,c] :: R) = Two (C U R) := by
  apply cancel_even
  rw [even_C,F_pair nd sep]
  unfold Two
  simp only [conv_add_r,conv_mul_r,conv_X_r,even_C]

theorem C_cross (nd : (a :: b :: c :: x :: y :: z :: U).Nodup)
    (sep : Apart [a,b,c,x,y,z] R) :
    C (a :: b :: c :: x :: y :: z :: U) ([a,x] :: [a,b,c] :: [x,y,z] :: R) =
      Cross (C U R) := by
  apply cancel_even
  rw [even_C,F_cross nd sep]
  unfold Cross
  simp only [conv_add_r,conv_mul_r,conv_X_r,even_C]

private theorem C_step (u : Nat) (U : List Nat) (R : Pools) :
    C (u :: U) R = fun d =>
      C U R d + X (C U (R.filter (fun p => u ∉ p))) d := by
  funext d
  cases d with
  | zero => simp [C,X]
  | succ d => exact count_step u U d R

private theorem C_mono (U : List Nat) {R S : Pools} (sub : R ⊆ S) (d : Nat) :
    C U S d ≤ C U R d := by
  induction U generalizing R S d with
  | nil =>
    cases d with
    | zero =>
      by_cases e : S = []
      · have r : R = [] := by simpa [e] using sub
        simp [C,e,r]
      · simp [C,e]
    | succ d => simp [C]
  | cons u U ih =>
    rw [C_step,C_step]
    apply Nat.add_le_add (ih sub d)
    cases d with
    | zero => exact Nat.le_refl _
    | succ d =>
      refine ih ?_ d
      intro p m
      exact List.mem_filter.mpr ⟨sub (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩

/-- Adding a free label multiplies the generating function by 1+x. -/
def grow (f : SeqN) : SeqN := fun d => f d + X f d

private theorem grow_add (f g : SeqN) (s : Nat) :
    Nat.repeat grow s (fun d => f d + X g d) =
      fun d => Nat.repeat grow s f d + X (Nat.repeat grow s g) d := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Nat.repeat.eq_2,ih,Nat.repeat.eq_2,Nat.repeat.eq_2]
    funext d
    cases d with
    | zero => simp [grow,X]
    | succ d =>
      simp only [grow,X]
      omega

private theorem grow_le {f g : SeqN} (le : ∀ i, f i ≤ g i) (d : Nat) :
    grow f d ≤ grow g d := by
  apply Nat.add_le_add (le d)
  cases d with
  | zero => exact Nat.le_refl _
  | succ i => exact le i

private theorem grow_more (f : SeqN) {s : Nat} (nonempty : 0 < s) (d : Nat) :
    grow f d ≤ Nat.repeat grow s f d := by
  induction s with
  | zero => omega
  | succ s ih =>
    rw [Nat.repeat.eq_2]
    cases s with
    | zero => exact Nat.le_refl _
    | succ k =>
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- Adjoin any subset of the queried labels to a negative exterior set.
    Different choices give disjoint images. Equivalently the total
    polynomial dominates (1+x)^s times the negative polynomial,
    where s is the number of active queried labels. -/
theorem C_extend (U q : List Nat) (R : Pools) (d : Nat) :
    Nat.repeat grow (U.filter (fun x => x ∈ q)).length (C (avoid U q) R) d ≤
      C U R d := by
  induction U generalizing R d with
  | nil => exact Nat.le_refl _
  | cons u U ih =>
    rw [C_step]
    by_cases hit : u ∈ q
    · have av : avoid (u :: U) q = avoid U q := by simp [avoid,hit]
      have ex : (u :: U).filter (fun x => x ∈ q) = u :: U.filter (fun x => x ∈ q) := by
        simp [hit]
      rw [av,ex,List.length_cons,Nat.repeat.eq_2]
      apply Nat.le_trans (grow_le (ih R) d)
      apply Nat.add_le_add (Nat.le_refl _)
      cases d with
      | zero => exact Nat.le_refl _
      | succ i => exact C_mono U (List.filter_sublist ..).subset i
    · have av : avoid (u :: U) q = u :: avoid U q := by simp [avoid,hit]
      have ex : (u :: U).filter (fun x => x ∈ q) = U.filter (fun x => x ∈ q) := by
        simp [hit]
      rw [av,ex,C_step,grow_add]
      apply Nat.add_le_add (ih R d)
      cases d with
      | zero => exact Nat.le_refl _
      | succ i => exact ih _ i

theorem C_inject (U q : List Nat) (R : Pools) :
    C U (q :: R) = (fun _ => 0) ∨
    ∀ i, X (C (avoid U q) R) i ≤ C U (q :: R) i := by
  by_cases active : Touch q U
  · right
    obtain ⟨x,xu,xq⟩ := active
    have nonempty : x ∈ U.filter (fun x => x ∈ q) := List.mem_filter.mpr ⟨xu,decide_eq_true xq⟩
    intro i
    have t := Nat.le_trans (grow_more _ (List.length_pos_of_mem nonempty) i) (C_extend U q R i)
    rw [C_split U R q] at t
    exact Nat.le_of_add_le_add_left t
  · left
    have eq : avoid U q = U := List.filter_eq_self.mpr (fun x xu =>
      decide_eq_true (fun xq => active ⟨x,xu,xq⟩))
    funext d
    have split := congrFun (C_split U R q) d
    rw [eq] at split
    omega

#print axioms even_C
#print axioms C_extend
#print axioms C_inject
end HHW.Scale.Weighted.Level
