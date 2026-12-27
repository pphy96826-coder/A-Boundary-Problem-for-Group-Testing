import Budget.RainbowEndpoint
import Budget.RainbowHingeExtract
import Budget.RainbowCentral
import Budget.RainbowPlan

/-!
# From an equality decision tree to the ordinary and exceptional costs

The continuation budget r is read directly from the height of the
decision subtree. Each vertex with at least three earlier contacts
is charged once. The discarded vertices and the private-set argument
need only this weaker count.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (Independent degree neighbours total)
open Stability (incidences offset)

variable {n g d q ρ w : Nat} {t : Frame n g} {M : Labels} {R : Groups}

private theorem contact_charge {G : Graph.Edges} {L Y : Labels}
    (live : ∀ i ∈ Y, 1 ≤ degree G L i) :
    2*Y.length + (Y.filter (fun i => decide (2 < degree G L i))).length ≤
      total Y (degree G L) + (priv (contacts G L) Y).length := by
  induction Y with
  | nil => simp [total,priv]
  | cons i Y ih =>
    have low := ih (fun j m => live _ (.tail _ m))
    have pos := live i (.head _)
    change _ ≤ degree G L i + total Y (degree G L) + _
    have ident : (contacts G L i).length = degree G L i := rfl
    by_cases one : degree G L i=1 <;> by_cases big : 2 < degree G L i <;>
      simp [priv,big,ident,one] at low ⊢ <;> omega

private theorem contact_cap {r : Nat}
    (hg : 4 ≤ g) (hlen : t.Y.length=d-1) (hd : 1 ≤ d)
    (live : ∀ i ∈ t.Y, 1 ≤ degree t.G t.L i) (short : t.b ≤ r)
    (early : t.G.length+r+(g+2)/2 ≤ 2*d+S d (g-1))
    (line : 2*S d (g-1)+(g-1)*(q*(q+1))=2*d*q)
    (bad : q*(q+3)+2 ≤ 2*(g/2-1)+2*U q+2*ρ) :
    total t.Y (degree t.G t.Y)+g*(q*(q+1))+2*t.γ+2*(r-t.b)+2 ≤
      2*t.Y.length*q+2*(U q+ρ) := by
  have earlier : 2*t.Y.length + t.γ ≤ total t.Y (degree t.G t.L)+t.b := contact_charge live
  have incidence := Graph.incidence t.loopless t.initial.2.1 t.initial.2.2.symm
  have eg : (g-1)*(q*(q+1)) + q*(q+1) = g*(q*(q+1)) := by
    rw [← Nat.succ_mul,show (g-1).succ=g by omega]
  have ed : 2*t.Y.length*q + 2*q = 2*d*q := by
    rw [← Nat.add_mul,show 2*t.Y.length+2=2*d by omega]
  have eq : q*(q+3)=q*(q+1)+2*q := by
    rw [show q+3=q+1+2 by omega,Nat.mul_add,Nat.mul_comm q 2]
  omega

theorem input_of_failure (hg : 4 ≤ g) (hd : 1 ≤ d)
    (s : Solvable (g+d) d (2*d+S d (g-1))) (bad : graphCredit g d < g/2-1) :
    ∃ (t : Frame (g+d) g) (q ρ : Nat), Nonempty (Input t d q ρ) := by
  obtain ⟨q,ρ,hq,hr,_,_,rare,special,line,gap⟩ := prepare hg hd s bad
  obtain ⟨p⟩ := critical hd (by omega) s
  obtain ⟨L,Y,T,e,ylen,low⟩ := p.early_isolated hd (by omega : 1 ≤ g) (by omega)
  obtain ⟨A,X,l,xlen⟩ := p.late_isolated (by omega : 1 ≤ g) (by omega)
  have cap : 2*p.K.length+2*0+(g-1)*(q*(q+1)) ≤ 2*(X.length*(q+2)) := by
    have := p.late
    rw [xlen,Nat.mul_add d]
    rw [Nat.mul_assoc 2 d q] at line
    omega
  obtain ⟨B,scene,last,length,sizes,_⟩ := l.scene_at p.simpleK hq cap
  have flat : B.flatten ⊆ X := by
    intro v m
    have either := List.mem_append.mp (l.partition.symm.subset
      (last.subset (List.mem_append_right _ m)))
    exact either.resolve_left (fun a => (nodup_split scene.data.clean).2.2 _ a m)
  have pair : ∀ v ∈ B.flatten, (contacts p.K A v).length=2 := by
    intro v m
    have lo := l.at_least_two (flat m)
    rcases scene.data.shape v m with ⟨u,eq⟩ | ⟨u,w,eq⟩
    · simp [eq] at lo
    simp [eq]
  have force := p.forced
  rw [show g+d-d=g by omega] at force
  let t : Frame (g+d) g := {
    G := p.G, K := p.K, L := L, Y := Y, A := A, B := B, x := p.x, y := p.y,
    first := e.partition, last := last, firstLabels := e.size,
    lastLabels := by have := l.size; omega, lastColors := by omega,
    loopless := p.loopG, simple := p.simpleG, labels := e.labels, late := scene,
    pair := pair, old := p.old, edge := p.edge, forced := force,
    unique := fun W nd dom iw _ => l.unique_empty W nd dom iw (by omega) }
  let r := p.rem-(g+2)/2
  have room : T.length ≤ r := by unfold r; omega
  have short : t.b ≤ r :=
    Nat.le_trans ((show (priv (contacts p.G L) Y).Nodup from
      List.Pairwise.filter _ e.nd.2.1).length_le_of_subset e.marked) room
  have tree : Budget (IndependentSets p.G (g+d) L.length) r := by
    apply independent_budget p.tree (d:=d-1) (by rw [e.size]; omega)
      (by rw [e.size]; omega) p.domG
    · rw [Nat.sub_add_cancel hd]
      exact fun _ f => f
    rw [e.size]
    unfold r
    omega
  have early : t.G.length+r+(g+2)/2 ≤ 2*d+S d (g-1) := by
    have := p.early
    change p.G.length + (p.rem-(g+2)/2) + _ ≤ _
    omega
  refine ⟨t,q,ρ,⟨⟨T,r,hg,hq,hr,special,ylen,?_,fun _ m => (sizes _ m).2,e,room,tree,?_⟩⟩⟩
  · intro one
    change Y.length=_
    have := rare.mp one
    omega
  exact contact_cap hg ylen hd (fun _ m => e.live m) short early line gap

private theorem ledger_split (h : Hinge t M R) :
    incidences t.G t.Y t.Y =
      t.centerCost M+incidences t.G (meet R.flatten t.Y) (meet R.flatten t.Y)+
        2*incidences t.G (meet R.flatten t.Y) t.Z := by
  obtain ⟨nz,nc,_⟩ := nodup_split (t.parts.symm.nodup t.initial.2.1)
  have cross := Stability.separate t.simple t.parts t.initial.2.1
  have center := Stability.separate t.simple h.combined nc
  have sep : Near.Separated t.G (meet M t.Y) (meet R.flatten t.Y) :=
    fun _ x _ y => h.outside _ (mem_meet.mp x).1 _ (mem_meet.mp y).1
  rw [separated_cost sep] at center
  have zs : Near.Separated t.G t.Z t.Z :=
    fun _ x _ y => t.stable _ (mem_meet.mp x).1 _ (mem_meet.mp y).1
  rw [separated_cost zs,Stability.split_right t.simple h.combined nc nz,
    Stability.transpose t.simple nz (meet_nd h.clean.1 _),
    Stability.transpose t.simple nz (meet_nd h.clean.2.1 _)] at cross
  unfold Frame.centerCost Frame.inside
  omega

private theorem ledger_count (h : Hinge t M R) (k : Central t M w) :
    (t.sizes R).sum+((t.inside M).length+w) = t.Y.length+(t.ordinaryMarks R+w-t.Z.length) := by
  have parts := t.parts.length_eq
  have combined := h.combined.length_eq
  rw [List.length_append] at parts combined
  have le := central_count h k
  unfold Frame.sizes Frame.inside Frame.ordinaryMarks at *
  rw [sum_u]
  omega

private theorem ledger_exact (h : Hinge t M R) (k : Central t M w) (q : Nat) :
    2*((t.inside M).length+w)*q+t.centerGap M q w =
      t.centerCost M+2*(q*(q+1)) := by
  have low := central_floor h k
  have eq := J_eq q ((t.inside M).length+w)
  unfold Frame.centerGap
  omega

private theorem ledger_total (h : Hinge t M R) (k : Central t M w) (q : Nat) :
    2*t.Y.length*q + 2*(t.ordinaryMarks R+w-t.Z.length)*q +
      t.ordinaryDeficit R q+2*t.ε R+t.centerGap M q w =
      total t.Y (degree t.G t.Y)+g*(q*(q+1)) := by
  have first := ledger_split h
  have a := ordinary_formula t.loopless t.simple h.clean.2.1 h.ordinary_apart h.ordinary t.Z q
  have b := ledger_exact h k q
  have e := congrArg (fun x => 2*x*q) (ledger_count h k)
  simp only [Nat.mul_add,Nat.add_mul] at e
  have p : g*(q*(q+1))=R.length*(q*(q+1))+2*(q*(q+1)) :=
    by rw [← h.count,Nat.add_mul]
  change _ = incidences t.G t.Y t.Y+_
  unfold Frame.ordinaryDeficit Frame.ε Frame.sizes at *
  rw [List.map_map]
  simp only [Function.comp_def,Nat.mul_assoc 2 _ q] at a b e ⊢
  rw [Nat.add_mul (t.inside M).length w q] at b
  omega

theorem certify (s : Input t d q ρ) (h : Hinge t M R) (k : Central t M w) :
    Certified s M R w := by
  let a := t.ordinaryMarks R+w-t.Z.length
  have charge := ledger_exact h k q
  have c : Cost q ρ a (t.inside M).length w (t.ordinaryDeficit R q)
      (t.ε R) (t.centerGap M q w) t.γ (s.r-t.b) (t.sizes R) := by
    refine ⟨s.hq,s.hr,Nat.le_trans (List.length_filter_le _ _) (s.width _ h.mem),k.1,rfl,?_,?_,?_⟩
    · intro r
      have l := ledger_count h k
      rw [s.rare r] at l
      have nz : (g-1)*q = (t.sizes R).length*q+q := by
        have len : (t.sizes R).length=R.length := List.length_map ..
        rw [← Nat.succ_mul,show (t.sizes R).length.succ=g-1 by have := h.count; omega]
      unfold a
      omega
    · have eq := J_eq q ((t.inside M).length+w)
      have floor := central_floor h k
      omega
    have tot := ledger_total h k q
    have cap := s.cap
    unfold a
    omega
  have zero := c.zero
  have eq : t.ordinaryMarks R+w=t.Z.length := by
    have le := central_count h k
    unfold a at zero
    omega
  rw [zero] at c
  exact ⟨h,k,eq,charge,c⟩

theorem certified_of_input (s : Input t d q ρ) : ∃ M R w, Certified s M R w := by
  obtain ⟨M,R,c⟩ := input_hinge s
  obtain ⟨w,k⟩ := central_exists c
  exact ⟨M,R,w,certify s c k⟩

#print axioms input_of_failure
#print axioms certified_of_input

end HHW.ExactPairs.Rainbow.Terminal
