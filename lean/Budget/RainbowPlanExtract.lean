import Budget.RainbowPlan
import Budget.RainbowAugment

/-! # From one covered part to the two cliques and their available budget -/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (degree total)
open Stability (incidences)

variable {n g d q ρ x : Nat} {t : Frame n g} {s : Input t d q ρ}
  {M : Labels} {R : Groups}

private theorem count_covered {G : Graph.Edges} {X U Z : Labels}
    (cap : ∀ i ∈ X, degree G Z i ≤ 1)
    (free : ∀ i ∈ X, i ∈ U ↔ degree G Z i = 0) :
    incidences G X Z = (minus X U).length := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    have tail := ih (fun _ m => cap _ (.tail _ m)) (fun _ m => free _ (.tail _ m))
    have small := cap _ (.head _)
    have eq := free _ (.head _)
    change degree G Z i + incidences G X Z = _
    rw [tail]
    by_cases m : i ∈ U
    · rw [eq.mp m,Nat.zero_add]
      simp [minus,m]
    have pos := Nat.one_le_iff_ne_zero.mpr (fun h => m (eq.mpr h))
    rw [Nat.le_antisymm small pos,Nat.add_comm]
    simp [minus,m]

namespace Certified

variable (c : Certified s M R 1)
include c

/-- The size constraint leaves no vertex of the merged class in L. -/
theorem full : M ⊆ t.Y := by
  have size := c.cost.one_size rfl
  have cap := s.width _ c.hinge.mem
  have nd : (t.inside M).Nodup := meet_nd c.hinge.clean.1 t.Y
  have sub : t.inside M ⊆ M := (List.filter_sublist ..).subset
  have all := filled nd sub (by omega)
  exact fun _ m => (mem_meet.mp (all m)).2

theorem full_inside : t.inside M = M :=
  List.filter_eq_self.mpr (fun _ m => decide_eq_true (c.full m))

/-- Any earlier contact in L lies in A, since a contact outside A
    would belong to this same terminal class. -/
theorem labels_in_P (m : x ∈ M) : contacts t.G t.L x ⊆ t.P := by
  intro i mi
  obtain ⟨edge,il⟩ := mem_contacts.mp mi
  have ia := (t.last_mem (t.inL il)).resolve_right (fun ib =>
    t.initial.2.2 _ il (c.full (t.same_clique c.hinge.mem m ib (t.old _ _ edge))))
  exact mem_meet.mpr ⟨ia,il⟩

theorem full_contact (m : x ∈ M) :
    1 ≤ degree t.G t.P x ∧ degree t.G t.Z x ≤ 1 := by
  obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil _
    (List.length_pos_iff.mp (s.isolated.live (c.full m)))
  have ip := c.labels_in_P m mi
  obtain ⟨ia,il⟩ := mem_meet.mp ip
  have edge := (mem_contacts.mp mi).1
  have pos : i ∈ contacts t.G t.P x := mem_contacts.mpr ⟨edge,ip⟩
  have fresh : i ∉ contacts t.G t.Z x :=
    fun h => t.initial.2.2 _ il (mem_meet.mp (mem_contacts.mp h).2).2
  have nd : (i::contacts t.G t.Z x).Nodup :=
    List.nodup_cons.mpr ⟨fresh,List.Pairwise.filter _ (t.simple _)⟩
  have sub : i::contacts t.G t.Z x ⊆ contacts t.K t.A x := by
    refine List.cons_subset.mpr ⟨mem_contacts.mpr ⟨t.old _ _ edge,ia⟩,?_⟩
    intro j h
    obtain ⟨e,z⟩ := mem_contacts.mp h
    exact mem_contacts.mpr ⟨t.old _ _ e,(mem_meet.mp z).1⟩
  have le := nd.length_le_of_subset sub
  rw [List.length_cons,t.pair _ (group_mem c.hinge.mem m)] at le
  exact ⟨List.length_pos_of_mem pos,Nat.le_of_succ_le_succ le⟩

private theorem uncovered_iff (m : x ∈ M) : x ∈ t.uncovered M ↔ degree t.G t.Z x = 0 := by
  simp [Frame.uncovered,c.full_inside,m]

private theorem center_eq :
    t.centerCost M = total M (degree t.G M) + 2*(minus M (t.uncovered M)).length := by
  unfold Frame.centerCost
  rw [c.full_inside,count_covered (fun _ m => (c.full_contact m).2)
    (fun _ m => c.uncovered_iff m)]
  rfl

/-- The added vertex sees each covered vertex exactly once. Deleting it
    from the decomposition gives the split and the bounds in (6) and (7). -/
theorem split_plan : ∃ I J B, Split s M R I J B := by
  have size := c.cost.one_size rfl
  rw [c.full_inside] at size
  have cap := c.cost.augmented rfl c.charge
  rw [c.center_eq] at cap
  have sub : t.uncovered M ⊆ M :=
    (show t.uncovered M ⊆ t.inside M from (List.filter_sublist ..).subset).trans
      (List.filter_sublist ..).subset
  have support : Near.Support t.G M 2 := by
    rw [← c.full_inside]
    exact c.hinge.center
  obtain ⟨I,J,part,left,right,marked,charge⟩ :=
    Terminal.augmented s.hq t.loopless t.simple c.hinge.clean.1 sub support c.central.2.1 size cap
  have len := part.length_eq
  rw [List.length_append] at len
  have totalCost := c.charge
  rw [c.center_eq,← charge] at totalCost
  obtain ⟨B,pay,small,ilen,jlen,ordinary⟩ := c.cost.split
    (a₀:=I.length+1) (b₀:=J.length) (f:=incidences t.G I J + (minus J (t.uncovered M)).length)
    rfl (by omega) (by omega)
  refine ⟨I,J,B,c,c.full,part,left,right,?_,pay,small,ilen,jlen,?_⟩
  · intro i m
    obtain ⟨im,notFree⟩ := mem_minus.mp (marked m)
    exact Nat.one_le_iff_ne_zero.mpr (fun eq => notFree ((c.uncovered_iff im).mpr eq))
  intro H h
  exact ordinary _ (List.mem_map_of_mem h)

end Certified

#print axioms Certified.full_contact
#print axioms Certified.split_plan

end HHW.ExactPairs.Rainbow.Terminal
