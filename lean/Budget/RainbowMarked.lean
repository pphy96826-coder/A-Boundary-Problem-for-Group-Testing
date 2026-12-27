import Budget.RainbowStability

/-!
# Peeling at minimum degree plus a binary mark

Each step removes the closed neighbourhood A of a vertex x of
minimum degree plus mark. The deleted edges and marks cost at least
choose(|A| + mark x, 2). Retaining the pivots and blocks gives the
supporting-line penalties and the cost of all missing internal edges.
-/

namespace HHW.ExactPairs.Rainbow.Marked
open Graph Near Stability

abbrev Entry := Nat × Labels
abbrev Steps := List Entry

variable {G : Graph.Edges} {X A B : Labels} {P : Steps}
  {w : Nat → Nat} {r s q x : Nat}

def mass (w : Nat → Nat) (e : Entry) := e.2.length + w e.1

def penalty (w : Nat → Nat) (q : Nat) (P : Steps) :=
  (P.map (fun e => offset (mass w e) q)).sum

/-- Twice the number of absent edges inside a block. -/
def missing (G : Graph.Edges) (A : Labels) :=
  A.length*A.length - (incidences G A A + A.length)

def losses (G : Graph.Edges) (P : Steps) :=
  (P.map (fun e => missing G e.2)).sum

def free (w : Nat → Nat) (Y : Labels) := Y.filter (fun i => decide (w i = 0))

def Stars (G : Graph.Edges) (P : Steps) :=
  ∀ e ∈ P, e.1 ∈ e.2 ∧ ∀ i ∈ e.2, i=e.1 ∨ i ∈ neighbours e.1 G

structure Packing (G : Graph.Edges) (X : Labels) (w : Nat → Nat) (P : Steps) : Prop where
  perm : (P.map Prod.snd).flatten.Perm X
  stars : Stars G P
  nd : (P.map Prod.fst).Nodup
  ind : Independent G (P.map Prod.fst)
  charged : ∀ q, X.length*q + X.length*q + penalty w q P + losses G P ≤
    incidences G X X + 2*total X w +
    P.length*(q*(q-1)) + 2*(free w (P.map Prod.fst)).length*q

theorem Packing.account (t : Packing G X w P) (q : Nat) :
    X.length*q + X.length*q + penalty w q P ≤
    incidences G X X + 2*total X w +
    P.length*(q*(q-1)) + 2*(free w (P.map Prod.fst)).length*q :=
  Nat.le_trans (Nat.le_add_right _ _) (t.charged q)

theorem Packing.inside (t : Packing G X w P) :
    P.map Prod.fst ⊆ X := by
  intro i m
  obtain ⟨e,ep,rfl⟩ := List.mem_map.mp m
  exact t.perm.subset (List.mem_flatten.mpr
    ⟨e.2,List.mem_map_of_mem ep,(t.stars _ ep).1⟩)

private theorem price (loopless : Loopless G)
    (simple : ∀ u, (neighbours u G).Nodup) (nd : X.Nodup)
    (perm : (A++B).Perm X) (one : w x ≤ 1)
    (min : ∀ i ∈ A, A.length + w x ≤ degree G X i + w i + 1) :
    (A.length+w x)*(A.length+w x) + incidences G B B + missing G A ≤
      incidences G X X + 2*total A w + (A.length+w x) := by
  obtain ⟨na,_,_⟩ := nodup_split (perm.symm.nodup nd)
  have lo := Turan.total_lower (f:=fun i => degree G X i + w i) min
  rw [total_add A (degree G X) w] at lo
  change _ ≤ incidences G A X + total A w + A.length at lo
  rw [split_right simple perm nd na] at lo
  have hi := max_internal loopless simple A
  have eq := separate simple perm nd
  unfold missing
  rcases (by omega : w x=0 ∨ w x=1) with e | e <;>
    simp only [e,Nat.add_zero,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at lo ⊢ <;>
    omega

theorem slopes (q : Nat) : q*(q+1)=q*(q-1)+2*q := by
  cases q with
  | zero => decide
  | succ k =>
    rw [Nat.succ_sub_one,show k.succ+1=k+2 by omega,Nat.mul_add,Nat.mul_comm _ 2]

private theorem join (loopless : Loopless G)
    (simple : ∀ u, (neighbours u G).Nodup) (nd : X.Nodup)
    (perm : (A++B).Perm X) (one : w x ≤ 1)
    (min : ∀ i ∈ A, A.length + w x ≤ degree G X i + w i + 1)
    (tail : Packing G B w P) (q : Nat) :
    X.length*q + X.length*q + penalty w q ((x,A)::P) + losses G ((x,A)::P) ≤
      incidences G X X + 2*total X w + ((x,A)::P).length*(q*(q-1)) +
      2*(free w (((x,A)::P).map Prod.fst)).length*q := by
  have eq := (offset_formula (A.length+w x) q).1
  rw [slopes q] at eq
  have charge := price loopless simple nd perm one min
  have prev := tail.charged q
  have len := perm.length_eq
  rw [List.length_append] at len
  have qty : X.length*q=A.length*q+B.length*q := by rw [← len,Nat.add_mul]
  have val : total X w = total A w + total B w := by
    simpa only [total,List.map_append,List.sum_append] using (perm.map w).sum_nat.symm
  have first : penalty w q ((x,A)::P) = offset (A.length+w x) q + penalty w q P := rfl
  have skip : losses G ((x,A)::P) = missing G A + losses G P := rfl
  rw [first,skip,List.length_cons,Nat.succ_mul P.length,List.map_cons]
  change _ ≤ _ + 2*(free w (x::P.map Prod.fst)).length*q
  rcases (by omega : w x=0 ∨ w x=1) with e | e
  · have side : free w (x::P.map Prod.fst) = x :: free w (P.map Prod.fst) := by
      simp [free,e]
    rw [side,List.length_cons,Nat.mul_succ 2 (free w (P.map Prod.fst)).length,Nat.add_mul _ 2 q]
    simp only [e,Nat.add_zero] at eq charge ⊢
    omega
  · have side : free w (x::P.map Prod.fst) = free w (P.map Prod.fst) := by
      simp [free,e]
    rw [side]
    have mul : (A.length+w x)*q=A.length*q+q := by rw [e,Nat.succ_mul]
    rw [mul] at eq
    omega

/-- Peel greedily, keeping all the chosen pivots and an inequality
    valid simultaneously for every integral supporting slope. -/
theorem peel (loopless : Loopless G) (simple : ∀ u, (neighbours u G).Nodup)
    (nd : X.Nodup) (binary : ∀ i, w i ≤ 1) :
    ∃ P : Steps, Packing G X w P := by
  suffices ∀ k, X.length ≤ k → ∃ P : Steps, Packing G X w P from
    this X.length (Nat.le_refl _)
  intro k
  induction k generalizing X with
  | zero =>
    intro le
    rw [List.eq_nil_of_length_eq_zero (by omega : X.length=0)]
    exact ⟨[],by constructor <;> simp [Stars,Independent,penalty,losses]⟩
  | succ k ih =>
    intro le
    by_cases empty : X = []
    · subst X
      exact ⟨[],by constructor <;> simp [Stars,Independent,penalty,losses]⟩
    obtain ⟨x,hx,lo⟩ := Turan.least (fun i => degree G X i + w i) empty
    let f := fun y => decide (y=x ∨ y ∈ neighbours x G)
    let A := X.filter f
    let B := X.filter (fun y => !(f y))
    have perm : (A++B).Perm X := List.filter_append_perm f X
    obtain ⟨na,nb,dis⟩ := nodup_split (perm.symm.nodup nd)
    have ax : A ⊆ X := (List.filter_sublist ..).subset
    have xa : x ∈ A := List.mem_filter.mpr ⟨hx,by simp [f]⟩
    have close : ∀ i ∈ A, i=x ∨ i ∈ neighbours x G :=
      fun i m => of_decide_eq_true (List.mem_filter.mp m).2
    have size : A.length ≤ degree G X x + 1 := by
      apply na.length_le_of_subset
        (l₂:=x::(neighbours x G).filter (fun i => decide (i ∈ X)))
      intro i m
      rcases close i m with eq | adj
      · exact List.mem_cons.mpr (.inl eq)
      · exact .tail _ (List.mem_filter.mpr ⟨adj,decide_eq_true (ax m)⟩)
    have min : ∀ i ∈ A, A.length + w x ≤ degree G X i + w i + 1 := by
      intro i m
      have := lo i (ax m)
      omega
    have len := perm.length_eq
    rw [List.length_append] at len
    have := List.length_pos_of_mem xa
    obtain ⟨P,tail⟩ := ih nb (by omega)
    refine ⟨(x,A)::P,?_,?_,?_,?_,join loopless simple nd perm (binary x) min tail⟩
    · rw [List.map_cons,List.flatten_cons]
      exact (tail.perm.append_left A).trans perm
    · intro e m
      rcases List.mem_cons.mp m with rfl | n
      · exact ⟨xa,close⟩
      · exact tail.stars e n
    · exact List.nodup_cons.mpr ⟨fun m => dis _ xa (tail.inside m),tail.nd⟩
    · apply tail.ind.cons loopless
      intro y m edge
      have bad := (List.mem_filter.mp (tail.inside m)).2
      simp [f,edge] at bad

theorem Packing.bounds (t : Packing G X w P) (bound : Support G X r)
    (other : Support G (free w X) s) :
    P.length ≤ r ∧ (free w (P.map Prod.fst)).length ≤ s := by
  have sub : free w (P.map Prod.fst) ⊆ free w X := by
    intro i m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨t.inside a,b⟩
  exact ⟨by simpa using bound _ t.nd t.inside t.ind,
    other _ (List.Pairwise.filter _ t.nd) sub (t.ind.subset (List.filter_sublist ..).subset)⟩

#print axioms peel
#print axioms Packing.bounds

end HHW.ExactPairs.Rainbow.Marked
