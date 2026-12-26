import Budget.PairBase

/-!
# A graph bound for tests of exactly two items

Edges are recorded with multiplicity. The Turán inequality used here
follows by removing the closed neighbourhood of a minimum-degree vertex.
A set of s vertices removed in this way accounts for at least s(s-1)
units of degree. Each removal reduces the independence bound by one.
-/

namespace HHW.ExactPairs.Graph

abbrev Edges := List (Nat × Nat)

def Loopless (E : Edges) := ∀ a b, (a,b) ∈ E → a ≠ b

def neighbours (x : Nat) : Edges → List Nat
  | [] => []
  | (a,b) :: E =>
    if x = a then b :: neighbours x E
    else if x = b then a :: neighbours x E else neighbours x E

def degree (E : Edges) (U : List Nat) (x : Nat) : Nat :=
  ((neighbours x E).filter (fun y => y ∈ U)).length

def Independent (E : Edges) (U : List Nat) :=
  ∀ x ∈ U, ∀ y ∈ U, y ∉ neighbours x E

def total (U : List Nat) (f : Nat → Nat) : Nat := (U.map f).sum

variable {E : Edges} {U V X G : List Nat} {x y p q r : Nat}

theorem adjacent : y ∈ neighbours x E ↔ (x,y) ∈ E ∨ (y,x) ∈ E := by
  induction E with
  | nil => simp [neighbours]
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    rw [neighbours]
    by_cases xa : x = a <;> by_cases xb : x = b <;>
      simp [xa,xb,ih] <;> grind

theorem Independent.subset (ok : Independent E U) (sub : V ⊆ U) : Independent E V :=
  fun _ m _ n => ok _ (sub m) _ (sub n)

theorem Independent.cons (loopless : Loopless E) (ok : Independent E U)
    (miss : ∀ y ∈ U, y ∉ neighbours x E) : Independent E (x :: U) := by
  intro i hi j hj
  rcases List.mem_cons.mp hi with rfl | hiU <;> rcases List.mem_cons.mp hj with rfl | hjU
  · intro loop
    exact loopless _ _ ((adjacent.mp loop).elim id id) rfl
  · exact miss _ hjU
  · intro hit
    exact miss _ hiU (adjacent.mpr (adjacent.mp hit).symm)
  · exact ok _ hiU _ hjU

theorem filter_lengths {α : Type} (l : List α) (f : α → Bool) :
    (l.filter f).length + (l.filter fun i => !(f i)).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : f a <;> simp [h] <;> omega

private theorem degree_mono (sub : V ⊆ U) : degree E V x ≤ degree E U x := by
  unfold degree
  induction neighbours x E with
  | nil => simp
  | cons y l ih =>
    by_cases yv : y ∈ V
    · simp [yv,sub yv,ih]
    by_cases yu : y ∈ U <;> simp [yv,yu] <;> omega

private theorem total_add (U : List Nat) (f g : Nat → Nat) :
    total U (fun x => f x + g x) = total U f + total U g := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

private theorem total_const (U : List Nat) (k : Nat) :
    total U (fun _ => k) = U.length * k := by
  induction U with
  | nil => simp [total]
  | cons a U ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

private theorem total_mono {f g : Nat → Nat}
    (le : ∀ x ∈ U, f x ≤ g x) : total U f ≤ total U g := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons a U ih =>
    exact Nat.add_le_add (le a (.head _)) (ih (fun x hx => le x (.tail _ hx)))

private theorem total_eq {f g : Nat → Nat}
    (eq : ∀ x ∈ U, f x = g x) : total U f = total U g :=
  Nat.le_antisymm (total_mono fun x h => Nat.le_of_eq (eq x h)) (total_mono fun x h => Nat.le_of_eq (eq x h).symm)

private theorem total_split (U : List Nat) (f : Nat → Nat) (p : Nat → Bool) :
    total U f = total (U.filter p) f + total (U.filter (fun y => !(p y))) f := by
  induction U with
  | nil => simp [total]
  | cons x U ih =>
    cases h : p x <;> simp [h,total] at * <;> omega

private theorem minimum (x : Nat) (U : List Nat) (f : Nat → Nat) :
    ∃ y ∈ x :: U, ∀ z ∈ x :: U, f y ≤ f z := by
  induction U generalizing x with
  | nil => exact ⟨x,.head _,fun _ h => (List.mem_singleton.mp h) ▸ Nat.le_refl _⟩
  | cons a U ih =>
    obtain ⟨y,hy,best⟩ := ih a
    by_cases le : f x ≤ f y
    · refine ⟨x,.head _,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_refl _
      · exact Nat.le_trans le (best z hz)
    · refine ⟨y,.tail _ hy,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · exact best z hz

private theorem tangent (s q : Nat) : s*q + s*q + s ≤ s*s + q*(q+1) := by
  by_cases small : s ≤ q
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le small
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_comm z s]
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q+1 ≤ s)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm z q]
    omega

/-- The integer supporting-line form of the complement of Turán's bound. -/
theorem turan (loopless : Loopless E) (nd : U.Nodup)
    (bounded : ∀ C : List Nat, C.Nodup → C ⊆ U → Independent E C → C.length ≤ r)
    (q : Nat) :
    U.length*q + U.length*q ≤ total U (degree E U) + r*(q*(q+1)) := by
  induction r generalizing U with
  | zero =>
    cases U with
    | nil => simp
    | cons x U =>
      have bad := bounded [x] (by simp) (by simp)
        (Independent.cons loopless (by simp [Independent]) (by simp))
      simp at bad
  | succ r ih =>
    by_cases empty : U = []
    · simp [empty]
    obtain ⟨z,V,eq⟩ : ∃ z V, U = z :: V := by
      cases U with
      | nil => contradiction
      | cons z V => exact ⟨z,V,rfl⟩
    obtain ⟨x,hx,least⟩ : ∃ x ∈ U, ∀ y ∈ U, degree E U x ≤ degree E U y := by
      rw [eq]
      exact minimum _ _ _
    let p := fun y => decide (y = x ∨ y ∈ neighbours x E)
    let A := U.filter p
    let B := U.filter (fun y => !(p y))
    have ndA : A.Nodup := List.Pairwise.filter _ nd
    have ndB : B.Nodup := List.Pairwise.filter _ nd
    have au : A ⊆ U := (List.filter_sublist ..).subset
    have bu : B ⊆ U := (List.filter_sublist ..).subset
    have len : A.length + B.length = U.length := filter_lengths U p
    have small : A.length ≤ degree E U x + 1 := by
      let nbr := (neighbours x E).filter (fun i => i ∈ U)
      have sub : A ⊆ x :: nbr := by
        intro i hi
        obtain ⟨iu,hit⟩ := List.mem_filter.mp hi
        rcases of_decide_eq_true hit with ix | ax
        · exact List.mem_cons.mpr (.inl ix)
        · exact .tail _ (List.mem_filter.mpr ⟨ax,decide_eq_true iu⟩)
      exact ndA.length_le_of_subset sub
    have along : A.length*A.length ≤ total A (degree E U) + A.length := by
      have le := total_mono (U := A) (f := fun _ => A.length)
        (g := fun y => degree E U y + 1) (fun y hy =>
          Nat.le_trans small (Nat.add_le_add_right (least _ (au hy)) _))
      rwa [total_const,total_add _ (degree E U) (fun _ => 1),total_const,Nat.mul_one] at le
    have lowerA := tangent A.length q
    have boundsB : ∀ C : List Nat, C.Nodup → C ⊆ B → Independent E C → C.length ≤ r := by
      intro C nc cb ic
      have clear : ∀ y ∈ C, y ≠ x ∧ y ∉ neighbours x E := by
        intro y cy
        have h := (List.mem_filter.mp (cb cy)).2
        simpa [p] using h
      have xm : x ∉ C := fun m => (clear _ m).1 rfl
      have less := bounded (x :: C) (List.nodup_cons.mpr ⟨xm,nc⟩)
        (List.cons_subset.mpr ⟨hx,cb.trans bu⟩)
        (ic.cons loopless (fun y m => (clear y m).2))
      exact Nat.le_of_succ_le_succ less
    have lowerB := ih ndB boundsB
    have subdeg := total_mono (U := B) (f := degree E B) (g := degree E U)
      (fun _ _ => degree_mono bu)
    have split : total U (degree E U) = total A (degree E U) + total B (degree E U) :=
      total_split U (degree E U) p
    rw [← len,Nat.add_mul,Nat.succ_mul]
    omega


private def point (i c x : Nat) := if x = i then c else 0

private theorem point_sum (nd : X.Nodup) (i c : Nat) :
    total X (point i c) = if i ∈ X then c else 0 := by
  induction X with
  | nil => simp [total]
  | cons x X ih =>
    obtain ⟨nx,nx'⟩ := List.nodup_cons.mp nd
    have e : total (x :: X) (point i c) = point i c x + total X (point i c) := rfl
    rw [e,ih nx']
    by_cases xi : x = i
    · subst x
      simp [point,nx]
    · simp [point,xi,Ne.symm xi]

private def weight (X G : List Nat) (x : Nat) :=
  (if x ∈ X then 1 else 0) + 2*(if x ∈ G then 1 else 0)

private theorem cost_step {a b : Nat} (ne : a ≠ b) :
    total X (fun x => degree ((a,b) :: E) X x + 2*degree ((a,b) :: E) G x) =
    total X (fun x => degree E X x + 2*degree E G x) +
    total X (fun x => point a (weight X G b) x + point b (weight X G a) x) := by
  rw [← total_add]
  apply total_eq
  intro x _
  by_cases xa : x = a
  · subst x
    simp [degree,neighbours,ne,point,weight,List.filter_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega
  by_cases xb : x = b
  · subst x
    simp [degree,neighbours,xa,point,weight,List.filter_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega
  simp [degree,neighbours,xa,xb,point]

/-- Each internal edge contributes two units of degree on X.
    A cross-edge contributes one unit, counted with weight two.
    Edges are allowed to occur more than once. -/
theorem incidence (loopless : Loopless E) (nd : X.Nodup) (disjoint : ∀ x ∈ X, x ∉ G) :
    total X (degree E X) + 2*total X (degree E G) ≤ 2*E.length := by
  have aux : total X (fun x => degree E X x + 2*degree E G x) ≤ 2*E.length := by
    induction E with
    | nil =>
      have z : (fun x => degree [] X x + 2*degree [] G x) = fun _ => 0 := by
        funext x
        simp [degree,neighbours]
      simp [z,total_const]
    | cons e E ih =>
      obtain ⟨a,b⟩ := e
      have prev := ih (fun i j h => loopless i j (.tail _ h))
      have inc : total X (fun x => point a (weight X G b) x + point b (weight X G a) x) ≤ 2 := by
        rw [total_add,point_sum nd,point_sum nd]
        by_cases ax : a ∈ X <;> by_cases bx : b ∈ X
        · simp [weight,ax,bx,disjoint _ ax,disjoint _ bx]
        · simp [weight,ax,bx]
          split <;> omega
        · simp [weight,ax,bx]
          split <;> omega
        · simp [ax,bx]
      rw [cost_step (loopless _ _ (.head _)),List.length_cons]
      omega
  rw [show (fun x => degree E X x + 2*degree E G x) =
    (fun x => degree E X x + (degree E G x + degree E G x)) from
    funext (fun x => by rw [Nat.two_mul])]
    at aux
  rw [total_add _ (degree E X),total_add] at aux
  rwa [Nat.two_mul (total X (degree E G))]

/-- Add the cross-edge lower bounds over all defective vertices. -/
theorem contact_bound (full : ∀ x ∈ X, 2 ≤ degree E G x) :
    2*X.length ≤ total X (degree E G) := by
  have le := total_mono (U := X) (f := fun _ => 2) (g := degree E G) full
  rwa [total_const,Nat.mul_comm] at le

#print axioms turan
#print axioms incidence

end HHW.ExactPairs.Graph
