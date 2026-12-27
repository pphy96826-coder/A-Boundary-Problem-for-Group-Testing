import Budget.RainbowWeighted

/-!
# Quantitative stability without any small-excess hypothesis

A minimum-degree peeling into blocks bounds the number of edges
between distinct blocks, even when they need not be cliques. This
bound retains all of the convex penalties for the block sizes.
-/

namespace HHW.ExactPairs.Rainbow.Discrepancy
open Graph Near Stability Marked

variable {G K : Graph.Edges} {X Y A B H : Labels} {D : Groups} {P : Steps}
  {r q u : Nat}

def groups (P : Steps) : Groups := P.map Prod.snd

def home (D : Groups) (u : Nat) :=
  (D.find? (fun H => decide (u ∈ H))).getD []

theorem home_eq (nd : D.flatten.Nodup) (hd : H ∈ D) (m : u ∈ H) :
    home D u = H := by
  unfold home
  cases eq : D.find? (fun I => decide (u ∈ I)) with
  | none => exact False.elim (List.find?_eq_none.mp eq H hd (decide_eq_true m))
  | some I =>
    have point := List.find?_some eq
    have hit : u ∈ I := of_decide_eq_true point
    exact unique_group nd (List.mem_of_find?_eq_some eq) hd hit m

def internal (K : Graph.Edges) (D : Groups) (u : Nat) :=
  degree K (home D u) u

def external (K : Graph.Edges) (X : Labels) (D : Groups) (u : Nat) :=
  degree K X u - internal K D u

theorem total_append (X Y : Labels) (f : Nat → Nat) :
    total (X++Y) f = total X f + total Y f := by
  simp [total]

theorem total_constant (X : Labels) (c : Nat) :
    total X (fun _ => c) = X.length*c := by
  induction X with
  | nil => simp [total]
  | cons x X ih =>
    change c + total X (fun _ => c) = _
    rw [ih,List.length_cons,Nat.succ_mul]
    omega

theorem total_sub (nd : X.Nodup) (na : A.Nodup) (sub : A ⊆ X) (f : Nat → Nat) :
    total A f ≤ total X f := by
  have nn : (minus X A).Nodup := List.Pairwise.filter _ nd
  have dis : Avoid (minus X A) A := fun i m => (mem_minus.mp m).2
  have perm : (minus X A ++ A).Perm X := by
    apply (List.perm_ext_iff_of_nodup (dis.nd nn na) nd).mpr
    intro i
    rw [List.mem_append,mem_minus]
    exact ⟨fun m => m.elim And.left (fun h => sub h),
      fun h => if a : i ∈ A then .inr a else .inl ⟨h,a⟩⟩
  have eq : total (minus X A ++ A) f = total X f := (perm.map f).sum_nat
  rw [total_append] at eq
  omega

private theorem sum_inside (loop : Loopless K)
    (simple : ∀ i, (neighbours i K).Nodup) (P : Steps)
    (f : Nat → Nat) (ok : ∀ e ∈ P, ∀ i ∈ e.2, f i = degree K e.2 i) (q : Nat) :
    total (groups P).flatten f + losses K P + P.length*(q*(q+1)) =
      2*((groups P).flatten.length*q) + penalty (fun _ => 0) q P := by
  induction P with
  | nil => simp [groups,total,losses,penalty]
  | cons e P ih =>
    have left := ih (fun a m => ok _ (.tail _ m))
    have atmost := max_internal loop simple e.2
    have eq : total e.2 f = incidences K e.2 e.2 :=
      congrArg List.sum (List.map_congr_left (ok _ (.head _)))
    have charge := (offset_formula e.2.length q).1
    have miss : missing K e.2 + incidences K e.2 e.2 + e.2.length =
        e.2.length*e.2.length := by unfold missing; omega
    have share : penalty (fun _ => 0) q (e::P) =
        offset e.2.length q + penalty (fun _ => 0) q P := rfl
    have split : losses K (e::P) = missing K e.2 + losses K P := rfl
    have flat : (groups (e::P)).flatten = e.2 ++ (groups P).flatten := rfl
    rw [share,split,flat,total_append,eq,List.length_append,Nat.add_mul,List.length_cons,
      Nat.succ_mul P.length]
    omega

theorem exposure (loop : Loopless K) (simple : ∀ i, (neighbours i K).Nodup)
    (nd : X.Nodup) (bound : Support K X r)
    (t : Marked.Packing K X (fun _ => 0) P) (q : Nat) :
    P.length ≤ r ∧ total X (external K X (groups P)) +
      2*penalty (fun _ => 0) q P ≤ 2*slack K X r q := by
  have flat : (groups P).flatten.Perm X := t.perm
  have clean := flat.symm.nodup nd
  have inside : ∀ e ∈ P, ∀ i ∈ e.2, internal K (groups P) i = degree K e.2 i := by
    intro e m i h
    unfold internal
    rw [home_eq clean (List.mem_map_of_mem m) h]
  have sum := sum_inside loop simple P _ inside q
  have val : total (groups P).flatten (internal K (groups P)) =
      total X (internal K (groups P)) := (flat.map _).sum_nat
  rw [val,flat.length_eq] at sum
  have each (i : Nat) (ix : i ∈ X) :
      external K X (groups P) i + internal K (groups P) i = degree K X i := by
    obtain ⟨A,a,m⟩ := List.mem_flatten.mp (flat.symm.subset ix)
    have sub : A ⊆ X := fun j jm => flat.subset (group_mem a jm)
    unfold external internal
    rw [home_eq clean a m]
    exact Nat.sub_add_cancel (Turan.induced_mono simple sub _)
  have cost : total X (external K X (groups P)) + total X (internal K (groups P)) =
      incidences K X X := by
    rw [←total_add]
    exact congrArg List.sum (List.map_congr_left each)
  have len : P.length ≤ r := by simpa using bound _ t.nd t.inside t.ind
  have price := t.charged q
  have no : free (fun _ => 0) (P.map Prod.fst) = P.map Prod.fst := by simp [free]
  rw [total_constant, Nat.mul_zero, no,List.length_map] at price
  have same : P.length*(q*(q+1)) = P.length*(q*(q-1))+2*P.length*q := by
    rw [Marked.slopes,Nat.mul_add P.length,Nat.mul_left_comm P.length 2 q,Nat.mul_assoc 2 P.length]
  have le := Nat.mul_le_mul_right (q*(q+1)) len
  unfold slack
  exact ⟨len,by omega⟩

#print axioms exposure

end HHW.ExactPairs.Rainbow.Discrepancy
