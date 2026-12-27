import Budget.RainbowLateCut
import Budget.RainbowPath

/-!
# One unit of slack at the terminal graph

If a terminal outside vertex has three contacts, the internal graph
is tight. Otherwise the stability lemma leaves one possible crossing
edge or one exceptional group. The former is covered by deleting a
single vertex, and the latter by the wider transition estimate.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (degree total)

variable {n r d g h q p a : Nat} {G : Graph.Edges} {L A X : Labels} {C B : Groups}

private theorem total_two (X : Labels) : total X (fun _ => 2)=2*X.length := by
  induction X with
  | nil => rfl
  | cons u X ih =>
    change 2+total X (fun _ => 2)=_
    rw [List.length_cons]
    omega

theorem Isolated.triplet (l : Isolated n r G A X [])
    (cap : 2*G.length + r*(p*(p+1)) ≤ 2*(X.length*(p+2))+2)
    (ax : a ∈ X) (high : 2 < (contacts G A a).length) : Near.Exact G X r p := by
  have low : ∀ x ∈ X, 2 ≤ degree G A x := fun _ m => l.at_least_two m
  have strict : 2*X.length < total X (degree G A) := by
    obtain ⟨le,eq⟩ := Turan.total_compare (B:=X) (f:=fun _ => 2) (g:=degree G A) low
    rw [total_two] at le eq
    exact Nat.lt_of_le_of_ne le (fun h => Nat.ne_of_lt high (eq h _ ax))
  have inc := Graph.incidence l.loopless l.nd.2.1 l.nd.2.2.symm
  have tur := Graph.turan l.loopless l.nd.2.1 l.inside p
  rw [Nat.mul_add X.length p 2] at cap
  unfold Near.Exact
  omega

theorem Critical.late_extra (s : Critical n d h) (hg : 1 ≤ g) (sz : n=d+g)
    (hq : 3 ≤ q) (hp : 3 ≤ p) (width : p+3 ≤ 2*q)
    (f : Front s.G n g q L C) (l : Isolated n (g-1) s.K A X [])
    (cap : 2*s.K.length+(g-1)*(p*(p+1)) ≤ 2*(X.length*(p+2))+2) : False := by
  obtain ⟨near,one,pay⟩ := l.nearby (q:=p) (by simpa using cap)
  by_cases high : ∃ a ∈ X, 2 < (contacts s.K A a).length
  · obtain ⟨a,ax,hi⟩ := high
    have tight := l.triplet cap ax hi
    obtain ⟨B,flat,len,sizes,_,apart⟩ := turan_general (q:=p) (by omega)
      l.loopless s.simpleK l.nd.2.1 l.inside tight
    have many : ∀ H ∈ B, 3 ≤ H.length := fun _ m => Nat.le_trans hp (sizes _ m).1
    have small : ∀ H ∈ B, H.length+2 ≤ 2*q := fun _ m => by have := (sizes _ m).2; omega
    have up : ∀ v ∈ X, v ≠ a → (contacts s.K A v).length ≤ 2 :=
      fun _ m ne => Nat.le_of_not_gt (fun big => ne (one _ m _ ax big hi))
    by_cases ae : a ∈ C.flatten
    · exact s.cut_late hg sz hq f l flat len many small ae ax up
        (fun _ i _ j ne _ u _ _ v _ => apart _ i _ j ne _ u _ v)
    exact s.clear_late hg hq f l flat len small
      (fun _ m e => up _ m (fun eq => ae (eq ▸ e)))
      (fun _ i _ j ne _ u _ _ v => apart _ i _ j ne _ u _ v)
  have up : ∀ v ∈ X, (contacts s.K A v).length ≤ 2 :=
    fun _ m => Nat.le_of_not_gt (fun big => high ⟨_,m,big⟩)
  obtain ⟨B,flat,len,_,plan⟩ := Near.partition hp l.loopless s.simpleK l.nd.2.1 l.inside near
  rcases plan with ⟨std,a,b,rare⟩ | ⟨out,apart,_⟩
  · have many : ∀ H ∈ B, 3 ≤ H.length := by
      intro H m
      have z := std _ m
      unfold Near.Standard at z
      omega
    have small : ∀ H ∈ B, H.length+2 ≤ 2*q := by
      intro H m
      have z := std _ m
      unfold Near.Standard at z
      omega
    by_cases ae : a ∈ C.flatten ∧ a ∈ X
    · apply s.cut_late hg sz hq f l flat len many small ae.1 ae.2 (fun _ m _ => up _ m)
      intro I i J j ne u ui ua v vj va adj
      exact (rare _ i _ j ne _ ui _ vj adj).elim (fun z => ua z.1) (fun z => va z.2)
    by_cases be : b ∈ C.flatten ∧ b ∈ X
    · apply s.cut_late hg sz hq f l flat len many small be.1 be.2 (fun _ m _ => up _ m)
      intro I i J j ne u ui ub v vj vb adj
      exact (rare _ i _ j ne _ ui _ vj adj).elim (fun z => vb z.2) (fun z => ub z.1)
    apply s.clear_late hg hq f l flat len small (fun _ m _ => up _ m)
    intro I i J j ne u ui ue v vj adj
    have ux := flat.subset (group_mem i ui)
    exact (rare _ i _ j ne _ ui _ vj adj).elim
      (fun z => ae ⟨z.1 ▸ ue,z.1 ▸ ux⟩) (fun z => be ⟨z.1 ▸ ue,z.1 ▸ ux⟩)
  have limits : ∀ H ∈ B, 2 ≤ H.length ∧ H.length+1 ≤ 2*q := by
    intro H m
    have z := out.1 _ m
    unfold Near.Standard Near.AdjacentSize at z
    omega
  have cl := l.scene_of_contacts flat (fun _ m => (limits _ m).1) apart up
  have last := (List.Perm.append_left A flat).trans l.partition
  obtain ⟨t⟩ := s.join hg sz (by omega) f l cl last len (fun _ m => (limits _ m).2)
  exact t.impossible

theorem no_late (hd : 1 ≤ d) (hg : 1 ≤ g) (sz : n=d+g)
    (hq : 3 ≤ q) (hp : 3 ≤ p) (width : p+3 ≤ 2*q)
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2))
    (lcap : 2*h+(g-1)*(p*(p+1)) ≤ 2*(d*(p+2))+2)
    (s : Solvable n d h) : False := by
  obtain ⟨path⟩ := critical hd (by omega) s
  obtain ⟨L,C,f⟩ := path.front hd hg sz (by omega : 2 ≤ q) ecap
  obtain ⟨A,X,l,len⟩ := path.late_isolated hg sz
  have late := path.late
  exact path.late_extra hg sz hq hp width f l (by rw [len]; omega)

#print axioms no_late

end HHW.ExactPairs.Rainbow
