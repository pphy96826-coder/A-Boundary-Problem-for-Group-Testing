import Budget.RainbowDiscrepancy
import Budget.RainbowExtract
import Budget.RainbowPath
import Budget.RainbowFormula

/-!
# A quadratic discrepancy in the common supporting slope

On an exact-pair path the early and terminal excesses cannot both
be small compared with the square of their common supporting slope.
This remains true if neither graph admits a partition into cliques.
-/

namespace HHW.ExactPairs
open Rainbow Graph Rainbow.Stability

variable {n g d h q p : Nat}

namespace Rainbow

private theorem count_contacts {X : Labels} {N : Neighbors}
    (live : ∀ x ∈ X, 1 ≤ (N x).length) :
    2*X.length ≤ total X (fun x => (N x).length) + (priv N X).length := by
  induction X with
  | nil => simp [total,priv]
  | cons x X ih =>
    have rest := ih (fun _ m => live _ (.tail _ m))
    have pos := live x (.head _)
    by_cases one : (N x).length = 1 <;>
      simp [total,priv,one] at rest ⊢ <;> omega

theorem Isolated.with_slack {r : Nat} {G : Graph.Edges} {L X F : Labels}
    (e : Isolated n r G L X F) (q : Nat) :
    2*(X.length*(q+2)) + slack G X r q ≤
      2*(G.length + F.length) + r*(q*(q+1)) := by
  obtain ⟨_,nx,dis⟩ := e.nd
  have pnd : (priv (contacts G L) X).Nodup := List.Pairwise.filter _ nx
  have short := pnd.length_le_of_subset e.marked
  have tur := Graph.turan e.loopless nx e.inside q
  have inc := Graph.incidence e.loopless nx dis.symm
  have low := count_contacts (N:=contacts G L) (fun y m => e.live (x:=y) m)
  change _ ≤ total X (degree G L) + _ at low
  rw [Nat.mul_add X.length q 2]
  unfold slack incidences
  omega

end Rainbow

/-- A lower bound for every pair of integral slopes p+2 and q+2.
    No hypothesis on the two excesses is required. -/
theorem two_slope_bound (hg : 1 ≤ g) (hd : 1 ≤ d)
    (hq : 1 ≤ q) (hp : p ≤ 2*q) (s : Solvable (g+d) d h) :
    31*(q*q) + 6*p + 126*((d-1)*(q+2)+(g+2)/2) + 252*(d*(p+2)) ≤
      378*h + 63*(g*(q*(q+1))) + 126*((g-1)*(p*(p+1))) +
      16*(q*p) + 2*(p*p) + 39*q + 36 := by
  obtain ⟨path⟩ := critical hd (by omega) s
  obtain ⟨L,Y,T,early,ly,cost⟩ := path.early_isolated hd hg (by omega)
  obtain ⟨A,X,late,lx⟩ := path.late_isolated hg (by omega)
  let Z := meet Y A
  let C := minus Y A
  have part : (Z++C).Perm Y := List.filter_append_perm (fun i => decide (i ∈ A)) Y
  have sub : C ⊆ X := by
    intro i m
    obtain ⟨iy,ia⟩ := mem_minus.mp m
    exact (List.mem_append.mp (late.partition.symm.subset (early.right iy))).resolve_left ia
  have ind : Independent path.G Z := fun _ i _ j edge =>
    late.labels _ (mem_meet.mp i).2 _ (mem_meet.mp j).2 (path.old _ _ edge)
  have compare := Discrepancy.two_graphs path.loopG path.loopK path.simpleG path.simpleK
    path.old early.nd.2.1 late.nd.2.1 part sub ind early.inside late.inside hg hq hp
  have ec := early.with_slack q
  have lc := late.with_slack p
  rw [ly] at ec
  rw [lx,List.length_nil] at lc
  have first := path.early
  have last := path.late
  omega

/-- In the balanced intervals, write R for the shadow bound and
    T for the graph bound. The left side includes 126 R + 252 T. -/
theorem two_slope_profile (hg : 2 ≤ g) (hq : 1 ≤ q) (hp : p ≤ 2*q)
    (a : g*q+1 ≤ d) (b : d-1 ≤ g*(q+1))
    (c : (g-1)*p ≤ d) (e : d ≤ (g-1)*(p+1)) (s : Solvable (g+d) d h) :
    31*(q*q)+6*p + 126*(2*d+(g/2-1)+S (d-1) g) + 252*(2*d+S d (g-1)) ≤
      378*h + 16*(q*p) + 2*(p*p) + 39*q + 36 := by
  have ec := S_interval (m:=g) (q:=q) (d:=d-1) (by omega) (by omega) b
  have lc := S_interval (m:=g-1) (q:=p) (d:=d) (by omega) c e
  have lt := two_slope_bound (by omega) (by omega) hq hp s
  rw [Nat.mul_assoc g q,Nat.mul_assoc 2 (d-1)] at ec
  rw [Nat.mul_assoc (g-1) p,Nat.mul_assoc 2 d] at lc
  rw [Nat.mul_add (d-1),Nat.mul_add d] at lt
  omega

/-- Common-slope specialization. -/
theorem quadratic_profile (hg : 2 ≤ g) (hq : 1 ≤ q)
    (lo : g*q+1 ≤ d) (top : d ≤ (g-1)*(q+1))
    (s : Solvable (g+d) d h) :
    13*(q*q) + 126*(2*d+(g/2-1)+S (d-1) g) + 252*(2*d+S d (g-1)) ≤
      378*h + 33*q + 36 := by
  have first := Nat.mul_le_mul_right q (by omega : g-1 ≤ g)
  have last := Nat.mul_le_mul_right (q+1) (by omega : g-1 ≤ g)
  have := two_slope_profile (p:=q) hg hq (by omega) lo (by omega) (by omega) top s
  omega

#print axioms two_slope_bound
#print axioms two_slope_profile
#print axioms quadratic_profile

end HHW.ExactPairs
