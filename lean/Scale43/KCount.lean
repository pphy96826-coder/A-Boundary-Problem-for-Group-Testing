import Scale43.KBase

/-!
# Synchronized counts for positive triples

The coefficient at degree d counts inputs of size d, d-2, and so on.
A free label acts by multiplication by 1+X. All other changes below
follow by excluding the negative branch of a query.
-/
namespace HHW.Scale.Weighted
open HHW.Lower HHW.Synchronization

variable {U q : List Nat} {R : Pools} {a b c x y z : Nat}

theorem F_split (U : List Nat) (R : Pools) (q : List Nat) :
    F U R = fun d => F (avoid U q) R d + F U (q :: R) d := by
  funext d
  unfold F Components.joint total
  induction levels d with
  | nil => rfl
  | cons k D ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [count_split U k R q, ih]
    omega

private theorem F_zero (U : List Nat) (R : Pools) :
    F U R 0 = if R = [] then 1 else 0 := by
  simp [F, Components.joint, total, show levels 0 = [0] by decide]

private theorem F_one (U : List Nat) (R : Pools) :
    F U R 1 = count U 1 R := by
  simp [F, Components.joint, total, show levels 1 = [1] by decide]

private theorem F_two_more (U : List Nat) (R : Pools) (d : Nat) :
    F U R (d+2) = F U R d + count U (d+2) R := by
  have next : levels (d+2) = levels d ++ [d+2] := by
    have ne : (d+1)%2 ≠ d%2 := by omega
    unfold levels
    rw [List.range_succ, List.range_succ (n := d+1), Nat.add_mod_right]
    simp [List.filter_append, ne]
  simp [F, Components.joint, total, next]

private theorem F_step (u : Nat) (U : List Nat) (R : Pools) (d : Nat) :
    F (u :: U) R (d+1) = F U R (d+1) + F U (R.filter (fun p => u ∉ p)) d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp [F_one, F_zero, count_step]
    | 1 =>
      rw [F_two_more, F_two_more, F_zero, F_zero, F_one, count_step]
      have : count U (0+2) R = count U (1+1) R := rfl
      omega
    | k+2 =>
      rw [show k+2+1 = k+1+2 by omega, F_two_more, F_two_more, F_two_more, ih k (by omega),
        count_step]
      have : count U (k+1+2) R = count U (k+2+1) R := rfl
      omega

private theorem free (c : Nat) (U : List Nat) (R : Pools) (sep : Apart [c] R) :
    F (c :: U) R = fun d => F U R d + X (F U R) d := by
  have clean : R.filter (fun p => c ∉ p) = R :=
    List.filter_eq_self.mpr (fun p hp => decide_eq_true (sep p hp c (by simp)))
  funext d
  cases d with
  | zero => simp [F_zero, X]
  | succ d => rw [F_step, clean]; rfl

theorem F_free (nd : (c :: U).Nodup) (sep : Apart [c] R) :
    F (c :: U) R = fun d => F U R d + X (F U R) d :=
  let _ := nd
  free c U R sep

private def pairFactor (f : SeqN) : SeqN := fun d => 2 * X f d + X (X f) d

private theorem X_add (f g : SeqN) :
    X (fun d => f d + g d) = fun d => X f d + X g d := by
  funext d
  cases d <;> rfl

private theorem free_two (b c : Nat) (U : List Nat) (R : Pools) (sep : Apart [b,c] R) :
    F (b :: c :: U) R = fun d => F U R d + pairFactor (F U R) d := by
  have hb : Apart [b] R := fun p hp i hi => sep p hp i (by simp at hi; simp [hi])
  have hc : Apart [c] R := fun p hp i hi => sep p hp i (by simp at hi; simp [hi])
  rw [free _ _ _ hb, free _ _ _ hc, X_add]
  funext d
  simp only [pairFactor]
  omega

private theorem free_three (a b c : Nat) (U : List Nat) (R : Pools) (sep : Apart [a,b,c] R) :
    F (a :: b :: c :: U) R = fun d => F U R d + A (F U R) d := by
  have ha : Apart [a] R := fun p hp i hi => sep p hp i (by simp at hi; simp [hi])
  have hbc : Apart [b,c] R := fun p hp i hi => sep p hp i (.tail _ hi)
  rw [free _ _ _ ha, free_two _ _ _ _ hbc, X_add]
  funext d
  cases d <;> simp only [pairFactor, A, X] <;> omega

private theorem avoid_id {U q : List Nat} (miss : ∀ i ∈ U, i ∉ q) :
    avoid U q = U := List.filter_eq_self.mpr (fun i hi => decide_eq_true (miss i hi))

private theorem miss3 (nd : (a :: b :: c :: U).Nodup) : ∀ i ∈ U, i ∉ [a,b,c] := by
  intro i hi
  simp at nd ⊢
  grind

theorem F_triple (nd : (a :: b :: c :: U).Nodup) (sep : Apart [a,b,c] R) :
    F (a :: b :: c :: U) ([a,b,c] :: R) = A (F U R) := by
  have e := F_split (a :: b :: c :: U) R [a,b,c]
  have av : avoid (a :: b :: c :: U) [a,b,c] = U := by
    simpa [avoid] using avoid_id (miss3 nd)
  rw [av, free_three _ _ _ _ _ sep] at e
  exact funext (fun d => (Nat.add_left_cancel (congrFun e d)).symm)

/-- Only b,c from the specified pool are still available. -/
private theorem F_pairpool (sep : Apart [b,c] R) (miss : ∀ i ∈ U, i ∉ q)
    (hb : b ∈ q) (hc : c ∈ q) :
    F (b :: c :: U) (q :: R) = pairFactor (F U R) := by
  have e := F_split (b :: c :: U) R q
  have av : avoid (b :: c :: U) q = U := by
    simpa [avoid, hb, hc] using avoid_id miss
  rw [av, free_two _ _ _ _ sep] at e
  exact funext (fun d => (Nat.add_left_cancel (congrFun e d)).symm)

private theorem F_onepool (sep : Apart [c] R) (miss : ∀ i ∈ U, i ∉ q) (hc : c ∈ q) :
    F (c :: U) (q :: R) = X (F U R) := by
  have e := F_split (c :: U) R q
  have av : avoid (c :: U) q = U := by
    simpa [avoid, hc] using avoid_id miss
  rw [av, free _ _ _ sep] at e
  exact funext (fun d => (Nat.add_left_cancel (congrFun e d)).symm)

private theorem A_add (f g : SeqN) :
    A (fun d => f d + g d) = fun d => pairFactor f d + (A g d + Hit f d) := by
  funext d
  simp only [A, pairFactor, Hit, X_add]
  omega

theorem F_single (nd : (a :: b :: c :: U).Nodup) (sep : Apart [a,b,c] (q :: R)) :
    F (a :: b :: c :: U) ((a :: q) :: [a,b,c] :: R) =
      fun d => A (F U (q :: R)) d + Hit (F (avoid U q) R) d := by
  have e := F_split (a :: b :: c :: U) ([a,b,c] :: R) (a :: q)
  have dis : Apart [a,b,c] R := fun p hp => sep p (.tail _ hp)
  have bc : Apart [b,c] R := fun p hp i hi => dis p hp i (.tail _ hi)
  have bb : b ∉ q := sep q (.head _) b (by simp)
  have cb : c ∉ q := sep q (.head _) c (by simp)
  have av : avoid (a :: b :: c :: U) (a :: q) = b :: c :: avoid U q := by
    have eq : U.filter (fun i => i ∉ a :: q) = avoid U q := by
      apply List.filter_congr
      intro i hi
      have ne : i ≠ a := by have := miss3 nd i hi; simp at this; exact this.1
      simp [ne]
    have ba : b ≠ a := by simp at nd; grind
    have ca : c ≠ a := by simp at nd; grind
    simpa [avoid, ba, ca, bb, cb] using eq
  have miss : ∀ i ∈ avoid U q, i ∉ [a,b,c] :=
    fun i hi => miss3 nd i (List.mem_filter.mp hi).1
  rw [av, F_triple nd dis, F_pairpool bc miss (by simp) (by simp)] at e
  have eq := congrArg A (F_split U R q)
  rw [A_add] at eq
  rw [eq] at e
  exact funext (fun d => (Nat.add_left_cancel (congrFun e d)).symm)

theorem F_pair (nd : (a :: b :: c :: U).Nodup) (sep : Apart [a,b,c] R) :
    F (a :: b :: c :: U) ([a,b] :: [a,b,c] :: R) = Two (F U R) := by
  have e := F_split (a :: b :: c :: U) ([a,b,c] :: R) [a,b]
  have av : avoid (a :: b :: c :: U) [a,b] = c :: U := by
    have miss : ∀ i ∈ U, i ∉ [a,b] := by
      intro i hi
      have := miss3 nd i hi
      simp at this ⊢
      exact ⟨this.1,this.2.1⟩
    have ca : c ≠ a := by simp at nd; grind
    have cb : c ≠ b := by simp at nd; grind
    simpa [avoid,ca,cb] using avoid_id miss
  have hc : Apart [c] R := fun p hp i hi => sep p hp i (.tail _ <| .tail _ hi)
  rw [av, F_triple nd sep, F_onepool hc (miss3 nd) (by simp)] at e
  funext d
  have eq := congrFun e d
  simp only [A,Two] at eq ⊢
  omega

private theorem cross_expansion (f : SeqN) :
    A (A f) = fun d => pairFactor (pairFactor f) d + Cross f d := by
  funext d
  match d with
  | 0 | 1 | 2 | _+3 => simp only [A, pairFactor, Cross, X] <;> omega

theorem F_cross (nd : (a :: b :: c :: x :: y :: z :: U).Nodup)
    (sep : Apart [a,b,c,x,y,z] R) :
    F (a :: b :: c :: x :: y :: z :: U) ([a,x] :: [a,b,c] :: [x,y,z] :: R) =
      Cross (F U R) := by
  have e := F_split (a :: b :: c :: x :: y :: z :: U) ([a,b,c] :: [x,y,z] :: R) [a,x]
  have rem : (x :: y :: z :: U).Nodup :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).2
  have dis1 : Apart [a,b,c] ([x,y,z] :: R) := by
    intro p hp i hi
    rcases List.mem_cons.mp hp with rfl | mem
    · simp at nd hi ⊢
      grind
    · exact sep p mem i (by simp at hi ⊢; grind)
  have dis2 : Apart [x,y,z] R :=
    fun p hp i hi => sep p hp i (.tail _ <| .tail _ <| .tail _ hi)
  have bc : Apart [b,c] ([x,y,z] :: R) := fun p hp i hi => dis1 p hp i (.tail _ hi)
  have yz : Apart [y,z] R := fun p hp i hi => dis2 p hp i (.tail _ hi)
  have miss : ∀ i ∈ y :: z :: U, i ∉ [a,b,c] := fun i hi => miss3 nd i (.tail _ hi)
  have av : avoid (a :: b :: c :: x :: y :: z :: U) [a,x] = b :: c :: y :: z :: U := by
    have drop : ∀ i ∈ U, i ∉ [a,x] := by
      intro i hi
      have m1 := miss3 nd i (.tail _ <| .tail _ <| .tail _ hi)
      have m2 := miss3 rem i hi
      simp at m1 m2 ⊢
      exact ⟨m1.1,m2.1⟩
    have n : b ≠ a ∧ b ≠ x ∧ c ≠ a ∧ c ≠ x ∧ y ≠ a ∧ y ≠ x ∧ z ≠ a ∧ z ≠ x := by
      simp at nd
      grind
    obtain ⟨ba,bx,ca,cx,ya,yx,za,zx⟩ := n
    simpa [avoid,ba,bx,ca,cx,ya,yx,za,zx] using avoid_id drop
  rw [av, F_triple nd dis1, F_triple rem dis2, F_pairpool bc miss (by simp) (by simp),
    F_pairpool yz (miss3 rem) (by simp) (by simp), cross_expansion] at e
  exact funext (fun d => (Nat.add_left_cancel (congrFun e d)).symm)

#print axioms F_split
#print axioms F_free
#print axioms F_triple
#print axioms F_single
#print axioms F_pair
#print axioms F_cross
end HHW.Scale.Weighted
