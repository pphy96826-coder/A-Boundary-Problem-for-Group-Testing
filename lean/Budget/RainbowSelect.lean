import Budget.RainbowAssigned
import Budget.RainbowDesignate
import Budget.RainbowNoTwo

/-!
# Fixed leaves and the intact class at the merged node

One vertex on each side avoids all crossing edges. On the intact
side it can also be chosen to avoid every leaf of Z. We first fix
the designated leaves with these choices. Varying the intact vertex
then forces both of its contacts into the earlier label set.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (degree neighbours)
open Stability (incidences)
open Near (frontier mem_frontier)

variable {n g d q ρ B : Nat} {t : Frame n g} {s : Input t d q ρ}
  {M I J : Labels} {R : Groups} {i j : Nat}

theorem frontier_bound (G : Graph.Edges) (I J : Labels) :
    (frontier G I J).length ≤ incidences G I J := by
  classical
  induction I with
  | nil => simp [frontier]
  | cons i I ih =>
    change _ ≤ degree G J i + incidences G I J
    by_cases yes : ∃ j ∈ J, i ∈ neighbours j G
    · have step : frontier G (i::I) J=i::frontier G I J := by simp [frontier,yes]
      obtain ⟨j,m,e⟩ := yes
      have pos : 0 < degree G J i :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨adj_symm e,decide_eq_true m⟩)
      rw [step,List.length_cons]
      omega
    have step : frontier G (i::I) J=frontier G I J := by simp [frontier,yes]
    rw [step]
    omega

namespace Split
variable (p : Split s M R I J B)
include p

theorem clean : I.Nodup ∧ J.Nodup ∧ Avoid I J :=
  nodup_split (p.part.symm.nodup p.certified.hinge.clean.1)

theorem lowR : (frontier t.G J I).length ≤ incidences t.G I J := by
  rw [Stability.transpose t.simple p.clean.1 p.clean.2.1]
  exact frontier_bound _ _ _

theorem freshL : ∃ i ∈ I, ∀ j ∈ J, j ∉ neighbours i t.G := by
  have low := frontier_bound t.G I J
  have cap := p.bound
  have count := p.ilen
  have more := minus_add p.clean.1 (frontier t.G I J)
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
    (by omega : 0 < (minus I (frontier t.G I J)).length))
  obtain ⟨mi,out⟩ := mem_minus.mp m
  exact ⟨i,mi,fun j mj e => out (mem_frontier.mpr ⟨mi,j,mj,adj_symm e⟩)⟩

theorem freshR : ∃ j ∈ J, degree t.G t.Z j=0 ∧ ∀ i ∈ I, j ∉ neighbours i t.G := by
  have low := p.lowR
  have cap := p.bound
  have count := p.jlen
  let bad := frontier t.G J I ++ minus J (t.uncovered M)
  have more := minus_add p.clean.2.1 bad
  have len : bad.length=(frontier t.G J I).length+(minus J (t.uncovered M)).length :=
    List.length_append
  obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
    (by omega : 0 < (minus J bad).length))
  obtain ⟨mj,out⟩ := mem_minus.mp m
  have inU : j ∈ t.uncovered M := Classical.byContradiction
    (fun no => out (List.mem_append_right _ (mem_minus.mpr ⟨mj,no⟩)))
  exact ⟨j,mj,of_decide_eq_true (List.mem_filter.mp inU).2,
    fun i mi e => out (List.mem_append_left _ (mem_frontier.mpr ⟨mj,i,mi,e⟩))⟩

theorem locL (mi : i ∈ I) : i ∈ t.inside M := by
  rw [p.certified.full_inside]
  exact p.part.subset (List.mem_append_left _ mi)

theorem locR (mj : j ∈ J) : j ∈ t.inside M := by
  rw [p.certified.full_inside]
  exact p.part.subset (List.mem_append_right _ mj)

theorem ne (mi : i ∈ I) (mj : j ∈ J) : i ≠ j :=
  fun eq => p.clean.2.2 _ mi (eq.symm ▸ mj)

theorem one (mi : i ∈ I) : degree t.G t.Z i = 1 :=
  Nat.le_antisymm (p.certified.full_contact (mem_meet.mp (p.locL mi)).1).2 (p.marked _ mi)

theorem private_left (mi : i ∈ I) : ∃ a ∈ t.P, contacts t.G t.L i=[a] := by
  have im := (mem_meet.mp (p.locL mi)).1
  have size := p.certified.full_degree p.full im
  have lo : 1 ≤ degree t.G t.L i := s.isolated.live (p.full im)
  have one := p.one mi
  obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp
    (show (contacts t.G t.L i).length=1 from (by omega : degree t.G t.L i=1))
  exact ⟨a,p.certified.labels_in_P im (by simp [eq]),eq⟩

private theorem intact (a : Labels → Nat)
    (choose : ∀ H ∈ R, a H ∈ good t.G t.Y t.Z H)
    {z : Nat} (hz : z ∈ t.Z) (free : z ∉ (R.map (leaf t.G t.Z a)).flatten)
    (left : ∀ i ∈ I, contacts t.G t.Z i=[z]) (mj : j ∈ J) :
    degree t.G t.L j=2 ∧ degree t.G t.Z j=0 := by
  obtain ⟨i,mi,safe⟩ := p.freshL
  obtain ⟨w,eq⟩ := p.certified.hinge.panel_using a
    (fun _ m => (mem_good.mp (choose _ m)).1) (p.locL mi) (p.locR mj)
    (p.ne mi mj) (safe _ mj)
  have im := (mem_meet.mp (p.locL mi)).1
  have jm := (mem_meet.mp (p.locR mj)).1
  have zi := (mem_contacts.mp (show z ∈ contacts t.G t.Z i by simp [left _ mi])).1
  have only (v : Nat) (m : v ∈ w.W) (edge : v ∈ neighbours z t.G) : v=i ∨ v=j := by
    rw [eq,List.mem_cons,List.mem_cons] at m
    rcases m with rfl | rfl | other
    · exact .inl rfl
    · exact .inr rfl
    obtain ⟨H,h,rfl⟩ := List.mem_map.mp other
    exact False.elim (free (group_mem (List.mem_map_of_mem h)
      (mem_contacts.mpr ⟨adj_symm edge,hz⟩)))
  have two := w.intact p.certified.hinge.mem p.full im (by simp [eq]) jm (by simp [eq])
    (p.ne mi mj) hz zi only
  have nd : (contacts t.G t.P j).Nodup := List.Pairwise.filter _ (t.simple _)
  have le := nd.length_le_of_subset (l₂:=contacts t.G t.L j)
    (fun _ m => mem_contacts.mpr ⟨(mem_contacts.mp m).1,(mem_meet.mp (mem_contacts.mp m).2).2⟩)
  change _ ≤ degree t.G t.L j at le
  have cap := p.certified.full_degree p.full jm
  omega

theorem assign : Nonempty (Assigned s M R I J B) := by
  obtain ⟨i,mi,_⟩ := p.freshL
  obtain ⟨j,mj,dy,free⟩ := p.freshR
  obtain ⟨a,choose⟩ := p.certified.ordinary_choice
  obtain ⟨z,hz,_,perm,mates,center⟩ := p.certified.assign_leaves a choose
    (p.locL mi) (p.locR mj) (p.ne mi mj) (free _ mi) (p.one mi) dy
  have left (v : Nat) (m : v ∈ I) : contacts t.G t.Z v = [z] :=
    center _ (p.locL m) _ (p.locR mj) (p.ne m mj) (free _ m) (p.one m) dy
  have out := (List.nodup_cons.mp (perm.symm.nodup (meet_nd t.terminal.1 t.Y))).1
  have full := fun v m => p.intact a choose hz out left (j:=v) m
  exact ⟨⟨p,z,leaf t.G t.Z a,hz,left,fun _ m => p.private_left m,
    fun _ m => List.length_eq_zero_iff.mp (full _ m).2,
    fun _ m => ⟨p.certified.labels_in_P (mem_meet.mp (p.locR m)).1,(full _ m).1⟩,
    mates,perm⟩⟩

end Split

#print axioms Split.assign

end HHW.ExactPairs.Rainbow.Terminal
