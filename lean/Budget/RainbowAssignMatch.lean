import Budget.RainbowAssigned
import Budget.RainbowRequired

/-!
# Forced common contacts on the ordinary groups

A representative in J that avoids a prescribed common label can be
paired with a split representative. If every ordinary group below
the merged node could also avoid the label, the entire subtree would
contradict its required contact.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (degree neighbours)

variable {n g d q ρ B i j x k : Nat} {t : Frame n g} {s : Input t d q ρ}
    {M I J H : Labels} {R : Groups}

namespace Assigned

variable (a : Assigned s M R I J B)
include a

private theorem z_adj (m : i ∈ I) : a.z ∈ neighbours i t.G :=
  (mem_contacts.mp (show a.z ∈ contacts t.G t.Z i by simp [a.left _ m])).1

theorem side :
    ∀ j ∈ J, ∀ u ∈ contacts t.G t.L j, ∀ v ∈ contacts t.G t.L j,
      u ≠ v → (∀ i ∈ I, u ∉ contacts t.G t.L i) ∨ (∀ i ∈ I, v ∉ contacts t.G t.L i) := by
  obtain ⟨f⟩ := t.focus a.plan.certified.hinge.mem
  intro j jm u um v vm ne
  have sub := (a.both _ jm).1
  exact f.side a.leftsub a.mem (fun _ m => a.z_adj m) (a.rightsub jm)
    (sub um) (sub vm) (mem_contacts.mp um).1 (mem_contacts.mp vm).1 ne

private theorem in_good (h : H ∈ R) (zero : mark t.G t.Y t.Z H=0)
    (m : k ∈ a.group H) : k ∈ good t.G t.Y t.Z H := by
  have nil := List.length_eq_zero_iff.mp ((a.leaf_size h).trans zero)
  exact (a.group_mem_iff.mp m).1.resolve_right (by simp [nil])

private theorem force_group (f : Fork t M)
    (xi : i ∈ I) (xj : j ∈ J) (no : j ∉ neighbours i t.G)
    (xp : x ∈ t.P) (xj' : x ∉ contacts t.G t.L j) (xb : x ∈ f.bag) :
    ∃ H ∈ R, H ∈ f.a++f.b ∧ mark t.G t.Y t.Z H=0 ∧
      ∀ k ∈ a.group H, x ∈ contacts t.G t.L k := by
  have cert := a.plan.certified
  apply Classical.byContradiction
  intro none
  have pick (H : Labels) (h : H ∈ R) : ∃ k ∈ good t.G t.Y t.Z H,
      H ∈ f.a++f.b → mark t.G t.Y t.Z H=0 → x ∉ contacts t.G t.L k := by
    by_cases active : H ∈ f.a++f.b ∧ mark t.G t.Y t.Z H=0
    · have miss : ∃ k ∈ a.group H, x ∉ contacts t.G t.L k := by
        apply Classical.byContradiction
        intro all
        exact none ⟨H,h,active.1,active.2,fun k m => Classical.byContradiction
          (fun no => all ⟨k,m,no⟩)⟩
      obtain ⟨k,m,no⟩ := miss
      exact ⟨k,a.in_good h active.2 m,fun _ _ => no⟩
    obtain ⟨k,km⟩ := cert.has_good h
    exact ⟨k,km,fun m eq => False.elim (active ⟨m,eq⟩)⟩
  let b : Labels → Nat := fun H => if h : H ∈ R then Classical.choose (pick H h) else 0
  have chosen (H : Labels) (h : H ∈ R) :
      b H ∈ good t.G t.Y t.Z H ∧
      (H ∈ f.a++f.b → mark t.G t.Y t.Z H=0 → x ∉ contacts t.G t.L (b H)) := by
    simp only [b,dif_pos h]
    exact Classical.choose_spec (pick H h)
  have im := a.leftsub xi
  have jm := a.rightsub xj
  have ix : i ∈ t.inside M := mem_meet.mpr ⟨im,a.plan.full im⟩
  have jx : j ∈ t.inside M := mem_meet.mpr ⟨jm,a.plan.full jm⟩
  have diff : i ≠ j := fun eq => a.clean.2.2 _ xi (eq.symm ▸ xj)
  have di : degree t.G t.Z i=1 := congrArg List.length (a.left _ xi)
  have dj : degree t.G t.Z j=0 := congrArg List.length (a.right _ xj)
  obtain ⟨w,eq,unique⟩ :=
    cert.pick_using b (fun _ h => (chosen _ h).1) ix jx diff no (by omega)
  have two := w.two im (by simp [eq]) jm (by simp [eq]) diff
  obtain ⟨v,vm,zone,adj,zero⟩ := f.required w two unique xp xb
  have hit : x ∈ contacts t.G t.L v := mem_contacts.mpr ⟨adj,(mem_meet.mp xp).2⟩
  rw [eq] at vm
  rcases List.mem_cons.mp vm with rfl | rest
  · omega
  rcases List.mem_cons.mp rest with rfl | rest
  · exact xj' hit
  obtain ⟨H,h,rfl⟩ := List.mem_map.mp rest
  obtain ⟨mem,avoid⟩ := chosen H h
  obtain ⟨atH,deg⟩ := mem_good.mp mem
  have inH := (mem_meet.mp atH).1
  have below : H ∈ f.a++f.b := by
    rcases List.mem_append.mp zone with center | child
    · exact False.elim (cert.hinge.clean.2.2 _ center (group_mem h inH))
    have y : b H ∈ (f.a++f.b).flatten := by rw [List.flatten_append]; exact child
    obtain ⟨D,m,d⟩ := List.mem_flatten.mp y
    have same := unique_group t.terminal.2.1 (cert.hinge.sub h) (f.inside (.tail _ m)) inH d
    exact same.symm ▸ m
  exact avoid below (deg.symm.trans zero) hit

theorem matchP (room : ∀ H ∈ R, q/2+1 ≤ (a.group H).length)
    (safe : ∀ j ∈ J, ∃ i ∈ I, j ∉ neighbours i t.G) :
    ∀ u ∈ t.P, (∀ i ∈ I, u ∈ contacts t.G t.L i) →
      (∀ j ∈ J, u ∈ contacts t.G t.L j) ∨
      (∃ D ∈ a.A, (∀ y ∈ D, u ∈ contacts t.G t.L y) ∧
        ∀ y ∈ D, ∀ v ∈ contacts t.G t.L y, v ∉ contacts t.G t.L a.z) := by
  intro x xp all
  by_cases ok : ∀ j ∈ J, x ∈ contacts t.G t.L j
  · exact .inl ok
  have miss : ∃ j ∈ J, x ∉ contacts t.G t.L j := by
    apply Classical.byContradiction
    intro no
    exact ok (fun j m => Classical.byContradiction (fun out => no ⟨j,m,out⟩))
  obtain ⟨j,jm,xj⟩ := miss
  obtain ⟨i,im,ij⟩ := safe j jm
  obtain ⟨f⟩ := t.focus a.plan.certified.hinge.mem
  have ix := (mem_contacts.mp (all _ im)).1
  have xb := f.closeH _ (a.leftsub im) _ (mem_meet.mp xp).1 (t.old _ _ ix)
  obtain ⟨H,h,m,zero,hit⟩ := a.force_group f im jm ij xp xj xb
  have sub : a.group H ⊆ H := fun _ y => (mem_meet.mp (mem_good.mp (a.in_good h zero y)).1).1
  have size := room H h
  obtain ⟨k,km⟩ := List.exists_mem_of_ne_nil (a.group H) (List.length_pos_iff.mp (by omega))
  refine .inr ⟨a.group H,List.mem_map_of_mem h,hit,?_⟩
  intro y ym
  exact f.avoid_z (a.leftsub im) xp a.mem ix (a.z_adj im) m (sub km)
    (mem_contacts.mp (hit _ km)).1 (sub ym)

end Assigned

#print axioms Assigned.side
#print axioms Assigned.matchP

end HHW.ExactPairs.Rainbow.Terminal
