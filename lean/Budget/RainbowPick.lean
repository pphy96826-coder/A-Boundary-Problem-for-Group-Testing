import Budget.RainbowPlan

/-!
# Choosing ordinary representatives around a merged class

A panel meets every leaf of Z by an edge. If the chosen pair at M
uses precisely w edges into Z, the total number of incidences is
exactly |Z|, and each of these leaves has a unique panel neighbour.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (Independent degree neighbours total)
open Stability (incidences)

variable {n g d q ρ w x y z i j : Nat} {t : Frame n g} {s : Input t d q ρ}
  {M H : Labels} {R : Groups}

namespace Panel

/-- A missing contact would augment the panel inside Y. -/
theorem touches (p : Panel t) (hz : z ∈ t.Z) :
    ∃ i ∈ p.W, i ∈ neighbours z t.G := by
  apply Classical.byContradiction
  intro none
  obtain ⟨za,zy⟩ := mem_meet.mp hz
  have fresh : z ∉ p.W := fun m => t.terminal.2.2 _ za (p.later m)
  have ind : Independent t.G (z::p.W) :=
    p.stable.cons t.loopless (fun i m e => none ⟨i,m,e⟩)
  have le := t.support _ (List.nodup_cons.mpr ⟨fresh,p.clean⟩)
    (List.cons_subset.mpr ⟨zy,p.earlier⟩) ind
  rw [List.length_cons,p.width] at le
  omega

theorem exact_contacts (p : Panel t) (eq : incidences t.G p.W t.Z = t.Z.length) :
    ∀ z ∈ t.Z, ∃ i ∈ p.W, i ∈ neighbours z t.G ∧
      ∀ j ∈ p.W, j ∈ neighbours z t.G → j=i := by
  have low (z : Nat) (hz : z ∈ t.Z) : 1 ≤ degree t.G p.W z := by
    obtain ⟨i,m,e⟩ := p.touches hz
    exact List.length_pos_of_mem (mem_contacts.mpr ⟨e,m⟩)
  have nz : t.Z.Nodup := meet_nd t.terminal.1 _
  rw [Stability.transpose t.simple p.clean nz] at eq
  have count : total t.Z (fun _ => 1) = total t.Z (degree t.G p.W) := by
    change _ = incidences t.G t.Z p.W
    rw [eq]
    suffices ∀ W : Labels, total W (fun _ => 1) = W.length from this _
    intro W
    induction W with
    | nil => rfl
    | cons i W ih =>
      change 1 + total W (fun _ => 1) = W.length + 1
      rw [ih,Nat.add_comm]
  have one := (Turan.total_compare (f:=fun _ => 1) low).2 count
  intro z hz
  obtain ⟨i,m,e⟩ := p.touches hz
  refine ⟨i,m,e,?_⟩
  intro j h edge
  apply Classical.byContradiction
  intro ne
  have big : 2 ≤ (contacts t.G p.W z).length :=
    Near.two_distinct (mem_contacts.mpr ⟨edge,h⟩) (mem_contacts.mpr ⟨e,m⟩) ne
  change 2 ≤ degree t.G p.W z at big
  have := one z hz
  omega

end Panel

private theorem chosen (t : Frame n g) (a : Labels → Nat)
    (nd : R.flatten.Nodup) (apart : Near.Between t.G R)
    (choose : ∀ H ∈ R, a H ∈ t.inside H) :
    (R.map a).Nodup ∧ R.map a ⊆ meet R.flatten t.Y ∧ Independent t.G (R.map a) := by
  induction R with
  | nil => simp [Independent]
  | cons H R ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨_,nr,dis⟩ := nodup_split nd
    obtain ⟨nw,sub,ind⟩ := ih nr (fun _ m _ n => apart _ (.tail _ m) _ (.tail _ n))
      (fun _ m => choose _ (.tail _ m))
    have here := choose _ (.head _)
    have h := (mem_meet.mp here).1
    rw [List.map_cons,List.flatten_cons,meet_append]
    refine ⟨List.nodup_cons.mpr ⟨fun m => dis _ h (mem_meet.mp (sub m)).1,nw⟩,
      List.cons_subset.mpr ⟨List.mem_append_left _ here,
        sub.trans (List.subset_append_right ..)⟩,ind.cons t.loopless ?_⟩
    intro i m
    obtain ⟨A,r,hi⟩ := List.mem_flatten.mp (mem_meet.mp (sub m)).1
    have diff : H ≠ A := fun eq => dis _ h (group_mem r (eq ▸ h))
    exact apart _ (.head _) _ (.tail _ r) diff _ h _ hi

/-- The ordinary choices can also be used when their contact count
    is unimportant, without requiring them to be good. -/
theorem Hinge.panel_using (c : Hinge t M R) (a : Labels → Nat)
    (choose : ∀ H ∈ R, a H ∈ t.inside H)
    (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) :
    ∃ p : Panel t, p.W = x::y::R.map a := by
  obtain ⟨nw,sub,ind⟩ := chosen t a c.clean.2.1 c.ordinary_apart choose
  obtain ⟨xm,xy⟩ := mem_meet.mp ix
  obtain ⟨ym,yy⟩ := mem_meet.mp iy
  have into : R.map a ⊆ R.flatten := fun _ h => (mem_meet.mp (sub h)).1
  have fresh (v : Nat) (m : v ∈ M) : v ∉ R.map a := fun h => c.clean.2.2 _ m (into h)
  have both : Independent t.G (x::y::R.map a) := by
    apply (ind.cons t.loopless (fun _ m => c.outside _ ym _ (into m))).cons t.loopless
    intro i m
    rcases List.mem_cons.mp m with rfl | h
    · exact free
    exact c.outside _ xm _ (into h)
  refine ⟨⟨x::y::R.map a,?_,?_,?_,?_,both⟩,rfl⟩
  · exact List.nodup_cons.mpr
      ⟨fun h => (List.mem_cons.mp h).elim ne (fresh _ xm),
        List.nodup_cons.mpr ⟨fresh _ ym,nw⟩⟩
  · exact List.cons_subset.mpr ⟨xy,List.cons_subset.mpr
      ⟨yy,fun _ m => (mem_meet.mp (sub m)).2⟩⟩
  · refine List.cons_subset.mpr ⟨group_mem c.mem xm,
      List.cons_subset.mpr ⟨group_mem c.mem ym,?_⟩⟩
    intro i h
    obtain ⟨A,r,m⟩ := List.mem_flatten.mp (into h)
    exact group_mem (c.sub r) m
  · rw [List.length_cons,List.length_cons,List.length_map]
    exact c.count

namespace Certified

variable (c : Certified s M R w)
include c

theorem has_good (h : H ∈ R) : ∃ i, i ∈ good t.G t.Y t.Z H := by
  obtain ⟨i,m,e⟩ := ordinary_rep (G:=t.G) (Y:=t.Y) (Z:=t.Z) h
    (c.cost.ordinary _ (List.mem_map_of_mem h))
  exact ⟨i,mem_good.mpr ⟨m,e⟩⟩

theorem ordinary_choice : ∃ a : Labels → Nat, ∀ H ∈ R, a H ∈ good t.G t.Y t.Z H := by
  let a : Labels → Nat := fun H => if h : H ∈ R then Classical.choose (c.has_good h) else 0
  refine ⟨a,?_⟩
  intro H h
  simp only [a,dif_pos h]
  exact Classical.choose_spec (c.has_good h)

theorem pick_using (a : Labels → Nat)
    (choose : ∀ H ∈ R, a H ∈ good t.G t.Y t.Z H)
    (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) (sum : degree t.G t.Z x + degree t.G t.Z y = w) :
    ∃ p : Panel t, p.W = x::y::R.map a ∧
      ∀ z ∈ t.Z, ∃ i ∈ p.W, i ∈ neighbours z t.G ∧
        ∀ j ∈ p.W, j ∈ neighbours z t.G → j=i := by
  obtain ⟨p,pe⟩ := c.hinge.panel_using a
    (fun _ h => (mem_good.mp (choose _ h)).1) ix iy ne free
  refine ⟨p,pe,p.exact_contacts ?_⟩
  have eq : incidences t.G (R.map a) t.Z = t.ordinaryMarks R := by
    unfold incidences total Frame.ordinaryMarks
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left (fun H h => (mem_good.mp (choose H h)).2))
  rw [pe]
  change degree t.G t.Z x + (degree t.G t.Z y + incidences t.G (R.map a) t.Z) = _
  have := c.marks
  omega

theorem pick (ix : x ∈ t.inside M) (iy : y ∈ t.inside M) (ne : x ≠ y)
    (free : y ∉ neighbours x t.G) (sum : degree t.G t.Z x + degree t.G t.Z y = w) :
    ∃ p : Panel t, x ∈ p.W ∧ y ∈ p.W ∧
      ∀ z ∈ t.Z, ∃ i ∈ p.W, i ∈ neighbours z t.G ∧
        ∀ j ∈ p.W, j ∈ neighbours z t.G → j=i := by
  obtain ⟨a,choose⟩ := c.ordinary_choice
  obtain ⟨p,pe,one⟩ := c.pick_using a choose ix iy ne free sum
  exact ⟨p,by simp [pe],by simp [pe],one⟩

end Certified

#print axioms Certified.pick
#print axioms Certified.pick_using
#print axioms Hinge.panel_using

end HHW.ExactPairs.Rainbow.Terminal
