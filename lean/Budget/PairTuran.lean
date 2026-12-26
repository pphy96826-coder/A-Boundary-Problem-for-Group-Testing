import Budget.PairGraph

/-!
# A Turán lower bound for dense exact-pair testing

Follow a positive outcome whenever one is feasible and drop tests whose
negative outcome is forced. At the resulting leaf the query graph has a
unique independent set of size n-d. Each vertex outside that set needs
at least two neighbours in it. On the d outside vertices the independence
number is at most n-d-1, so a separate Turán bound applies there.
-/

namespace HHW.ExactPairs
open Lower (Touch Valid)
open Graph

variable {n d h q : Nat} {P : List Nat → Prop}

namespace Graph

variable {E : Edges} {X G V U : List Nat} {x : Nat}

def Within (U : List Nat) (E : Edges) :=
  ∀ a b, (a,b) ∈ E → a ∈ U ∧ b ∈ U

def Cover (E : Edges) (X : List Nat) :=
  ∀ a b, (a,b) ∈ E → a ∈ X ∨ b ∈ X

private theorem pair_hit {a b : Nat} :
    Touch [a,b] X ↔ a ∈ X ∨ b ∈ X := by
  rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch]
  simp [Touch]

/-- The positive edges alone determine a single candidate. Every
    omitted question had a forced negative answer on the retained inputs. -/
private theorem path (t : Tree n h P) (feasible : ∃ X, P X) :
    ∃ E : Edges, E.length ≤ h ∧ Loopless E ∧ Within (List.range n) E ∧ ∃ X, P X ∧ Cover E X ∧
      ∀ Y, P Y → Cover E Y → X.Perm Y := by
  induction t with
  | leaf one =>
    obtain ⟨X,hx⟩ := feasible
    exact ⟨[],by simp,by simp [Loopless], by simp [Within], X,hx,by simp [Cover],fun Y hy _ => one X Y hx hy⟩
  | @ask _ P a b ha hb ne _ _ no yes =>
    by_cases can : ∃ X, P X ∧ Touch [a,b] X
    · obtain ⟨E,len,nd,dom,X,⟨hx,hit⟩,covers,unique⟩ := yes can
      refine ⟨(a,b) :: E,by simp [len],?_,?_,X,hx,?_,?_⟩
      · intro i j mem
        rcases List.mem_cons.mp mem with eq | prev
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact ne
        · exact nd i j prev
      · intro i j mem
        rcases List.mem_cons.mp mem with eq | prev
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact ⟨List.mem_range.mpr ha,List.mem_range.mpr hb⟩
        · exact dom i j prev
      · intro i j mem
        rcases List.mem_cons.mp mem with eq | prev
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact pair_hit.mp hit
        · exact covers i j prev
      · intro Y hy cy
        exact unique Y ⟨hy,pair_hit.mpr (cy a b (.head _))⟩
          (fun i j m => cy i j (.tail _ m))
    · have miss : ∀ X, P X → ¬ Touch [a,b] X := fun X hx hit => can ⟨X,hx,hit⟩
      obtain ⟨Y,hy⟩ := feasible
      obtain ⟨E,len,nd,dom,X,⟨hx,_⟩,covers,unique⟩ := no ⟨Y,hy,miss Y hy⟩
      exact ⟨E,by omega,nd,dom,X,hx,covers,fun Z hz => unique Z ⟨hz,miss Z hz⟩⟩

private def diff (U V : List Nat) := U.filter (fun i => !(decide (i ∈ V)))

private theorem mem_diff : x ∈ diff U V ↔ x ∈ U ∧ x ∉ V := by simp [diff]

private theorem diff_length (nd : U.Nodup) (nv : V.Nodup) (sub : V ⊆ U) :
    (diff U V).length + V.length = U.length := by
  let f := fun i => decide (i ∈ V)
  have nd' : (U.filter f).Nodup := List.Pairwise.filter _ nd
  have eq : V.length = (U.filter f).length := by
    apply Nat.le_antisymm
    · exact nv.length_le_of_subset (fun i hi => List.mem_filter.mpr ⟨sub hi,decide_eq_true hi⟩)
    · exact nd'.length_le_of_subset (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  rw [eq,Nat.add_comm]
  exact filter_lengths U f

private theorem good_independent (hit : Cover E X) :
    Independent E (diff U X) := by
  intro a ha b hb adj
  have ax := (mem_diff.mp ha).2
  have bx := (mem_diff.mp hb).2
  rcases adjacent.mp adj with ab | ba
  · exact (hit a b ab).elim ax bx
  · exact (hit b a ba).elim bx ax

private theorem no_alternative (ok : Independent E V) (dom : Within U E)
    (unique : ∀ Y, Valid U d [] Y → Cover E Y → X.Perm Y)
    (size : d < U.length)
    (nd : U.Nodup) (member : x ∈ X) (nv : V.Nodup) (sub : V ⊆ U)
    (lead : V.head? = some x) :
    V.length ≤ U.length-d-1 := by
  apply Nat.le_of_not_gt
  intro many
  let C := V.take (U.length-d)
  have cc : C ⊆ V := List.take_subset ..
  have nc : C.Nodup := nv.sublist (List.take_sublist ..)
  have cu := cc.trans sub
  have len : C.length = U.length-d := by
    rw [show C = _ from rfl,List.length_take,Nat.min_eq_left (by omega)]
  have xc : x ∈ C := by
    have pos : U.length-d = (U.length-d-1)+1 := by omega
    cases V with
    | nil => simp at lead
    | cons y V =>
      simp at lead
      subst y
      unfold C
      rw [pos]
      exact List.mem_cons_self
  have hitC : Cover E (diff U C) := by
    intro a b ab
    obtain ⟨au,bu⟩ := dom a b ab
    by_cases ac : a ∈ C
    · exact .inr (mem_diff.mpr ⟨bu, fun bc => ok a (cc ac) b (cc bc) (adjacent.mpr (.inl ab))⟩)
    · exact .inl (mem_diff.mpr ⟨au,ac⟩)
  have eq := diff_length nd nc cu
  have val : Valid U d [] (diff U C) := by
    exact ⟨List.Pairwise.filter _ nd,(List.filter_sublist ..).subset,by omega,by simp⟩
  exact (mem_diff.mp ((unique _ val hitC).subset member)).2 xc

private theorem cross_degree (nd : U.Nodup) (size : d < U.length)
    (val : Valid U d [] X) (loopless : Loopless E) (dom : Within U E)
    (hit : Cover E X) (unique : ∀ Y, Valid U d [] Y → Cover E Y → X.Perm Y)
    (member : x ∈ X) : 2 ≤ degree E (diff U X) x := by
  let A := diff U X
  let B := diff A (neighbours x E)
  have na : A.Nodup := List.Pairwise.filter _ nd
  have nb : B.Nodup := List.Pairwise.filter _ na
  have ba : B ⊆ A := (List.filter_sublist ..).subset
  have au : A ⊆ U := (List.filter_sublist ..).subset
  have ax : x ∉ A := fun m => (mem_diff.mp m).2 member
  have ok : Independent E (x :: B) :=
    ((good_independent hit).subset ba).cons loopless (fun y hy => (mem_diff.mp hy).2)
  have small := no_alternative ok dom unique size nd member
    (List.nodup_cons.mpr ⟨fun m => ax (ba m),nb⟩)
    (List.cons_subset.mpr ⟨val.2.1 member, ba.trans au⟩) rfl
  have len : A.length + X.length = U.length := diff_length nd val.1 val.2.1
  have split : (A.filter (fun i => i ∈ neighbours x E)).length + B.length = A.length :=
    filter_lengths A _
  have bound : (A.filter (fun i => i ∈ neighbours x E)).length ≤ degree E A x := by
    apply List.Nodup.length_le_of_subset (List.Pairwise.filter _ na)
    intro y hy
    obtain ⟨ya,ye⟩ := List.mem_filter.mp hy
    exact List.mem_filter.mpr ⟨of_decide_eq_true ye,decide_eq_true ya⟩
  rw [List.length_cons] at small
  rw [val.2.2.1] at len
  change 2 ≤ degree E A x
  omega

private theorem cost (nd : U.Nodup) (size : d < U.length)
    (val : Valid U d [] X) (loopless : Loopless E) (dom : Within U E)
    (hit : Cover E X) (unique : ∀ Y, Valid U d [] Y → Cover E Y → X.Perm Y)
    (q : Nat) :
    4*d + 2*(d*q) ≤ 2*E.length + (U.length-d-1)*(q*(q+1)) := by
  have bounded : ∀ C : List Nat, C.Nodup → C ⊆ X → Independent E C →
      C.length ≤ U.length-d-1 := by
    intro C nc cx ic
    cases C with
    | nil => exact Nat.zero_le _
    | cons x C =>
      exact no_alternative ic dom unique size nd (cx (.head _)) nc (cx.trans val.2.1) rfl
  have inside := turan loopless val.1 bounded q
  have outside := contact_bound (E := E) (G := diff U X) (X := X)
    (fun _ m => cross_degree nd size val loopless dom hit unique m)
  have sum := incidence (G := diff U X) loopless val.1
    (fun x m v => (mem_diff.mp v).2 m)
  rw [val.2.2.1] at inside outside
  omega

end Graph

/-- Dense-regime lower bound in a division-free form. Choosing
    q = d / (n-d-1) gives the balanced-partition value for n ≥ d+2. -/
theorem turan_lower (dn : d < n) (s : Solvable n d h) (q : Nat) :
    4*d + 2*d*q ≤ 2*h + (n-d-1)*q*(q+1) := by
  have feasible : ∃ X, Valid (List.range n) d [] X := by
    refine ⟨List.range d,List.nodup_range,?_,List.length_range,by simp⟩
    exact fun _ m => List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp m) dn)
  obtain ⟨E,len,loopless,dom,X,val,hit,unique⟩ := Graph.path s feasible
  have le := Graph.cost List.nodup_range (by simp [dn]) val loopless dom hit unique q
  rw [List.length_range] at le
  rw [Nat.mul_assoc,Nat.mul_assoc (n-d-1)]
  omega

/-- No tree of two-item pools identifies a unique good item. -/
theorem one_good_impossible (hd : 1 ≤ d) : ¬ Solvable (d+1) d h := by
  intro s
  have le := turan_lower (Nat.lt_succ_self _) s (h+1)
  rw [show d+1-d-1 = 0 by omega,Nat.zero_mul,Nat.zero_mul] at le
  have lo := Nat.mul_le_mul_right (h+1) (show 2 ≤ 2*d by omega)
  omega

#print axioms turan_lower
#print axioms one_good_impossible
end HHW.ExactPairs
