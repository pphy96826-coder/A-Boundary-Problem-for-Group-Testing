import Budget.RainbowPlan
import Budget.RainbowWeighted
import Budget.RainbowPick
import Budget.RainbowGeometry

/-!
# Excluding two covered parts at the merged node

When every merged vertex meets Z, charge one such contact to each
vertex. If vertices with just one contact formed a clique, the weighted
supporting line would force a further S(m+1,2) edges. This is impossible
when m = q. At full width a contact with an earlier label already rules
out any extra contact with Z. A panel with the two resulting vertices
contradicts the two subtree counts.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (Independent degree neighbours total)
open Stability (incidences)

variable {n g d q ρ w i : Nat} {t : Frame n g} {s : Input t d q ρ}
    {M : Labels} {R : Groups}

namespace Certified

variable (c : Certified s M R w)
include c

theorem width_full (eq : (t.inside M).length=q+1) : M ⊆ t.Y := by
  have inside : M ⊆ t.inside M :=
    filled (meet_nd c.hinge.clean.1 t.Y) (List.filter_sublist ..).subset
      (by rw [eq]; exact s.width _ c.hinge.mem)
  exact fun _ h => (mem_meet.mp (inside h)).2

theorem center_cap : (meet M t.L).length ≤ 1 := by
  have nd := c.hinge.clean.1
  have dis : Avoid (meet M t.L) (t.inside M) :=
    fun _ l y => t.initial.2.2 _ (mem_meet.mp l).2 (mem_meet.mp y).2
  have sub : meet M t.L ++ t.inside M ⊆ M :=
    List.append_subset.mpr ⟨(List.filter_sublist ..).subset,(List.filter_sublist ..).subset⟩
  have bound := (dis.nd (meet_nd nd _) (meet_nd nd _)).length_le_of_subset sub
  rw [List.length_append] at bound
  have big := c.cost.large
  have hw := c.cost.hw
  have top := s.width _ c.hinge.mem
  omega

/-- If M contains no earlier label, every earlier label adjacent to M
    must be a terminal leaf. The Z contacts use the same two slots. -/
theorem full_degree (full : M ⊆ t.Y) (hi : i ∈ M) :
    degree t.G t.L i + degree t.G t.Z i ≤ 2 := by
  have dis : Avoid (contacts t.G t.L i) (contacts t.G t.Z i) :=
    fun _ l z => t.initial.2.2 _ (mem_contacts.mp l).2 (mem_meet.mp (mem_contacts.mp z).2).2
  have nd := dis.nd (List.Pairwise.filter _ (t.simple i)) (List.Pairwise.filter _ (t.simple i))
  have sub : contacts t.G t.L i ++ contacts t.G t.Z i ⊆ contacts t.K t.A i := by
    intro j h
    rcases List.mem_append.mp h with l | z
    · obtain ⟨e,jl⟩ := mem_contacts.mp l
      have edge := t.old _ _ e
      refine mem_contacts.mpr ⟨edge,?_⟩
      exact (t.last_mem (t.inL jl)).resolve_right (fun jb =>
        t.initial.2.2 _ jl (full (t.same_clique c.hinge.mem hi jb edge)))
    obtain ⟨e,jz⟩ := mem_contacts.mp z
    exact mem_contacts.mpr ⟨t.old _ _ e,(mem_meet.mp jz).1⟩
  have bound := nd.length_le_of_subset sub
  rw [List.length_append,t.pair _ (group_mem c.hinge.mem hi)] at bound
  exact bound

end Certified

private theorem extra_contacts {G : Graph.Edges} {X V Z : Labels}
    (pos : ∀ i ∈ X, 1 ≤ degree G Z i)
    (single : ∀ i ∈ X, degree G Z i=1 → i ∈ V) :
    X.length+(minus X V).length ≤ incidences G X Z := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons i X ih =>
    have tail := ih (fun _ h => pos _ (.tail _ h)) (fun _ h => single _ (.tail _ h))
    have here := pos _ (.head _)
    have rule := single _ (.head _)
    change _ ≤ degree G Z i + incidences G X Z
    by_cases m : i ∈ V
    · simp [minus,m] at tail ⊢
      omega
    have extra : degree G Z i ≠ 1 := fun h => m (rule h)
    simp [minus,m] at tail ⊢
    omega

private theorem exception_floor {G : Graph.Edges} {X V Z : Labels}
    (loop : Graph.Loopless G) (simple : ∀ i, (neighbours i G).Nodup)
    (nd : X.Nodup) (sub : V ⊆ X) (bound : Near.Support G X 2) (one : Near.Support G V 1)
    (pos : ∀ i ∈ X, 1 ≤ degree G Z i)
    (single : ∀ i ∈ X, degree G Z i=1 → i ∈ V) :
    2*U X.length+2*X.length ≤ incidences G X X+2*incidences G X Z := by
  let k := (X.length+1)/2
  have line := weighted loop simple nd sub bound one k
  have contacts := extra_contacts pos single
  have eq := Balance.S_twice (by decide : 1 ≤ 2) (X.length+1)
  change 2*U X.length+2*k*(k+1) = 2*(X.length+1)*k at eq
  rw [Nat.mul_assoc 2 k,Marked.slopes,Nat.mul_succ 2 X.length,Nat.add_mul] at eq
  change _ ≤ incidences G X X + _ + _ + 2*1*k at line
  omega

namespace Certified

variable (c : Certified s M R 2)
include c

theorem two_covered (hi : i ∈ t.inside M) : 1 ≤ degree t.G t.Z i := by
  apply Nat.le_of_not_gt
  intro low
  have clear : i ∈ t.uncovered M := List.mem_filter.mpr ⟨hi,decide_eq_true (by omega)⟩
  have ind : Independent t.G [i] := by
    apply Graph.Independent.cons t.loopless <;> simp [Independent]
  have h := c.central.2.1 [i] (by simp) (by simp [clear]) ind
  simp at h

theorem two_witnesses :
    ∃ i ∈ t.inside M, ∃ j ∈ t.inside M, i ≠ j ∧ j ∉ neighbours i t.G ∧
      degree t.G t.Z i=1 ∧ degree t.G t.Z j=1 := by
  by_cases large : (t.inside M).length=q+1
  · have full := c.width_full large
    have one (i : Nat) (h : i ∈ t.inside M) : degree t.G t.Z i = 1 := by
      have low := c.two_covered h
      have hi := c.full_degree full (mem_meet.mp h).1
      have live : 1 ≤ degree t.G t.L i := s.isolated.live (mem_meet.mp h).2
      omega
    obtain ⟨i,im,j,jm,ne,miss⟩ := c.hinge.two
    exact ⟨i,im,j,jm,ne,miss,one _ im,one _ jm⟩
  have small : (t.inside M).length=q := by have := c.cost.cases; omega
  apply Classical.byContradiction
  intro none
  let V := (t.inside M).filter (fun i => decide (degree t.G t.Z i = 1))
  have sub : V ⊆ t.inside M := (List.filter_sublist ..).subset
  have one : Near.Support t.G V 1 := by
    intro W nd sw ind
    match W with
    | [] => simp
    | [_] => simp
    | i::j::_ =>
      have im := sw (.head _)
      have jm := sw (.tail _ (.head _))
      have ne : i ≠ j := fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))
      exact False.elim (none ⟨i,sub im,j,sub jm,ne,ind _ (.head _) _ (.tail _ (.head _)),
        of_decide_eq_true (List.mem_filter.mp im).2,of_decide_eq_true (List.mem_filter.mp jm).2⟩)
  have lo := exception_floor t.loopless t.simple (meet_nd c.hinge.clean.1 t.Y) sub
    c.hinge.center one (fun _ h => c.two_covered h)
    (fun _ h eq => List.mem_filter.mpr ⟨h,decide_eq_true eq⟩)
  change 2*U (t.inside M).length+2*(t.inside M).length ≤ t.centerCost M at lo
  rw [small] at lo
  have hi := c.cost.two_exceptional rfl small c.charge
  omega

theorem no_two : False := by
  obtain ⟨i,im,j,jm,ne,miss,di,dj⟩ := c.two_witnesses
  obtain ⟨p,ip,jp,unique⟩ := c.pick im jm ne miss (by omega)
  have find (u : Nat) (up : u ∈ p.W) (du : degree t.G t.Z u=1) :
      ∃ z ∈ t.Z, z ∈ neighbours u t.G ∧ ∀ v ∈ p.W, v ∈ neighbours z t.G → v=u := by
    change (contacts t.G t.Z u).length=1 at du
    obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp (by omega :
      0 < (contacts t.G t.Z u).length))
    obtain ⟨e,zs⟩ := mem_contacts.mp m
    obtain ⟨a,_,_,only⟩ := unique z zs
    exact ⟨z,zs,e,fun _ h hit => (only _ h hit).trans (only _ up (adj_symm e)).symm⟩
  obtain ⟨e,ez,ei,onlyE⟩ := find _ ip di
  obtain ⟨f,fz,fj,onlyF⟩ := find _ jp dj
  exact p.no_split c.hinge.mem c.center_cap (mem_meet.mp im).1 ip (mem_meet.mp jm).1 jp ne
    ez fz ei fj onlyE onlyF

end Certified

#print axioms Certified.two_witnesses
#print axioms Certified.no_two

end HHW.ExactPairs.Rainbow.Terminal
