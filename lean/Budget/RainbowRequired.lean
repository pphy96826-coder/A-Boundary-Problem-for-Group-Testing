import Budget.RainbowGeometry
import Budget.RainbowStability

/-!
# A required earlier contact below the merged color

All representatives in the chosen subtree send their terminal contacts
to leaves of that subtree. Even after removing the representatives
meeting Z, each earlier label there must still be reached.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (neighbours degree total)
open Stability (incidences)

variable {n g u v e z : Nat} {H I X : Labels} {t : Frame n g}

namespace Fork

variable (f : Fork t H)

private theorem skip_count (w : Panel t) (sub : X ⊆ meet f.zone w.W) :
    X.length ≤ (X.filter (fun i => decide (degree t.G t.Z i = 0))).length +
      incidences t.G X (meet f.bag t.Y) := by
  induction X with
  | nil => simp [incidences,total]
  | cons i X ih =>
    obtain ⟨m,sub⟩ := List.cons_subset.mp sub
    have low := ih sub
    have sum : incidences t.G (i::X) (meet f.bag t.Y)=
        degree t.G (meet f.bag t.Y) i + incidences t.G X (meet f.bag t.Y) := rfl
    rw [List.length_cons,sum,List.filter_cons]
    by_cases empty : degree t.G t.Z i = 0
    · simp only [empty,decide_true,if_true,List.length_cons]
      omega
    have pos : 1 ≤ degree t.G (meet f.bag t.Y) i := by
      obtain ⟨z,zm⟩ := List.exists_mem_of_ne_nil (contacts t.G t.Z i)
        (List.length_pos_iff.mp (Nat.pos_of_ne_zero empty))
      obtain ⟨adj,zz⟩ := mem_contacts.mp zm
      obtain ⟨za,zy⟩ := mem_meet.mp zz
      have zb := f.closed _ (mem_meet.mp m).1 _ za (t.old _ _ adj)
      exact List.length_pos_of_mem (mem_contacts.mpr ⟨adj,mem_meet.mpr ⟨zb,zy⟩⟩)
    simp only [empty,decide_false,if_false,Bool.false_eq_true]
    omega

theorem required (w : Panel t) (two : 2 ≤ (meet H w.W).length)
    (unique : ∀ z ∈ t.Z, ∃ i ∈ w.W, i ∈ neighbours z t.G ∧
      ∀ j ∈ w.W, j ∈ neighbours z t.G → j=i)
    (up : u ∈ t.P) (ub : u ∈ f.bag) :
    ∃ i ∈ w.W, i ∈ f.zone ∧ u ∈ neighbours i t.G ∧ degree t.G t.Z i=0 := by
  let V := meet f.zone w.W
  let X := V.filter (fun i => decide (degree t.G t.Z i=0))
  let D := meet f.bag t.Y
  let P := meet f.bag t.L
  have ba : f.bag ⊆ t.A := (List.subset_append_left _ _).trans f.lp.symm.subset
  have nb := (nodup_split f.nl).1
  have nw : V.Nodup := meet_nd (nodup_split f.nb).1 _
  have nd : D.Nodup := meet_nd nb _
  have into : V ⊆ w.W := fun _ m => (mem_meet.mp m).2
  have high : incidences t.G V D ≤ D.length := by
    rw [Stability.transpose t.simple nw nd]
    have one : ∀ v ∈ D, degree t.G V v ≤ 1 := by
      intro v vm
      obtain ⟨vb,vy⟩ := mem_meet.mp vm
      obtain ⟨i,_,_,only⟩ := unique _ (mem_meet.mpr ⟨ba vb,vy⟩)
      have clean : (contacts t.G V v).Nodup := List.Pairwise.filter _ (t.simple v)
      exact clean.length_le_of_subset (l₂:=[i]) (fun _ m => List.mem_singleton.mpr
        (only _ (into (mem_contacts.mp m).2) (mem_contacts.mp m).1))
    have le := (Turan.total_compare (f:=degree t.G V) (g:=fun _ => 1) one).1
    have constant (Y : Labels) : total Y (fun _ => 1)=Y.length := by
      induction Y with
      | nil => rfl
      | cons a Y ih =>
        change 1+total Y (fun _ => 1)=Y.length+1
        omega
    rw [constant] at le
    exact le
  have count : V.length=f.bag.length := by
    obtain ⟨c,a,b,_⟩ := f.loads w two
    have left := f.lenL
    have right := f.lenR
    unfold V zone bag
    simp only [meet_append,List.length_append]
    omega
  have low : V.length ≤ X.length+incidences t.G V D :=
    f.skip_count w (List.Subset.refl _)
  have split : P.length+D.length=f.bag.length := t.split_count ba
  have incl : X ⊆ V := (List.filter_sublist ..).subset
  have live (i : Nat) (m : i ∈ X) : degree t.G t.Z i=0 :=
    of_decide_eq_true (List.mem_filter.mp m).2
  apply Classical.byContradiction
  intro none
  have hit : Contacts t.G X t.A (P.erase u) := by
    intro i m z za adj
    have iz := (mem_meet.mp (incl m)).1
    have zb := f.closed _ iz _ za (t.old _ _ adj)
    have zl := (t.first_mem (t.leaves za)).resolve_right (fun zy => by
      have pos : 1 ≤ degree t.G t.Z i :=
        List.length_pos_of_mem (mem_contacts.mpr ⟨adj,mem_meet.mpr ⟨za,zy⟩⟩)
      have := live i m
      omega)
    have zu : z ≠ u := fun eq => none ⟨i,into (incl m),iz,eq ▸ adj,live i m⟩
    exact (meet_nd nb t.L).mem_erase_iff.mpr ⟨zu,mem_meet.mpr ⟨zb,zl⟩⟩
  have le := t.exchange_inside (W:=X) (List.Pairwise.filter _ nw)
    ((incl.trans into).trans w.earlier)
    (fun _ m a => False.elim (t.terminal.2.2 _ a (w.later (into (incl m)))))
    (w.stable.subset (incl.trans into)) hit
  have pu : u ∈ P := mem_meet.mpr ⟨ub,(mem_meet.mp up).2⟩
  have := List.length_pos_of_mem pu
  rw [List.length_erase_of_mem pu] at le
  omega

variable {i j k : Nat} {D : Labels}

include f in
theorem side (inc : I ⊆ H) (zz : z ∈ t.Z) (all : ∀ i ∈ I, z ∈ neighbours i t.G)
    (jh : j ∈ H) (up : u ∈ t.P) (vp : v ∈ t.P)
    (uj : u ∈ neighbours j t.G) (vj : v ∈ neighbours j t.G) (ne : u ≠ v) :
    (∀ i ∈ I, u ∉ contacts t.G t.L i) ∨ (∀ i ∈ I, v ∉ contacts t.G t.L i) := by
  obtain ⟨za,zy⟩ := mem_meet.mp zz
  obtain ⟨ua,ul⟩ := mem_meet.mp up
  obtain ⟨va,vl⟩ := mem_meet.mp vp
  have zu : z ≠ u := fun eq => t.initial.2.2 _ ul (eq ▸ zy)
  have zv : z ≠ v := fun eq => t.initial.2.2 _ vl (eq ▸ zy)
  have xy := f.split _ jh _ ua (t.old _ _ uj) _ va (t.old _ _ vj) ne
  by_cases miss : ∀ i ∈ I, u ∉ contacts t.G t.L i
  · exact .inl miss
  have hit : ∃ i ∈ I, u ∈ contacts t.G t.L i := by
    apply Classical.byContradiction
    intro none
    exact miss (fun _ m a => none ⟨_,m,a⟩)
  obtain ⟨i,im,iu⟩ := hit
  refine .inr ?_
  intro k km kv
  have left := f.split _ (inc im) _ za (t.old _ _ (all _ im))
    _ ua (t.old _ _ (mem_contacts.mp iu).1) zu
  have right := f.split _ (inc km) _ za (t.old _ _ (all _ km))
    _ va (t.old _ _ (mem_contacts.mp kv).1) zv
  have sep := f.sides
  unfold Avoid at sep
  grind

theorem avoid_z (ih : i ∈ H) (up : u ∈ t.P) (zz : z ∈ t.Z)
    (ui : u ∈ neighbours i t.G) (zi : z ∈ neighbours i t.G)
    (dm : D ∈ f.a++f.b) (kd : k ∈ D) (uk : u ∈ neighbours k t.G)
    (jd : j ∈ D) : Avoid (contacts t.G t.L j) (contacts t.G t.L z) := by
  intro v vj vz
  obtain ⟨za,zy⟩ := mem_meet.mp zz
  obtain ⟨ua,ul⟩ := mem_meet.mp up
  obtain ⟨vj,vl⟩ := mem_contacts.mp vj
  have vz := (mem_contacts.mp vz).1
  have uz : u ≠ z := fun eq => t.initial.2.2 _ ul (eq.symm ▸ zy)
  have split := f.split _ ih _ ua (t.old _ _ ui) _ za (t.old _ _ zi) uz
  have vb := (t.last_mem (t.inL vl)).resolve_left (fun va => t.stable _ za _ va vz)
  have vd := t.same_clique (f.inside (.tail _ dm)) jd vb (t.old _ _ vj)
  rcases List.mem_append.mp dm with a | b
  · have ul := f.closeL _ (group_mem a kd) _ ua (t.old _ _ uk)
    have zl := f.closeL _ (group_mem a vd) _ za (t.old _ _ (adj_symm vz))
    exact split.elim (fun e => f.sides _ zl e.2) (fun e => f.sides _ ul e.1)
  have ur := f.closeR _ (group_mem b kd) _ ua (t.old _ _ uk)
  have zr := f.closeR _ (group_mem b vd) _ za (t.old _ _ (adj_symm vz))
  exact split.elim (fun e => f.sides _ e.1 ur) (fun e => f.sides _ e.2 zr)

end Fork

#print axioms Fork.required
#print axioms Fork.side
#print axioms Fork.avoid_z

end HHW.ExactPairs.Rainbow.Terminal
