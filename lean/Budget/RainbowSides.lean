import Budget.RainbowRegions
import Budget.RainbowMates

/-!
# The two split representatives face opposite children

A direct independent-set replacement proves the needed capacity bound
on a child subtree. It takes the place of a separate matching theorem.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent neighbours)

variable {n g i j u v e d : Nat} {H : Labels} {t : Transition n g} {w : Trace t}

structure Mate (w : Trace t) (H : Labels) (u e : Nat) : Prop where
  center : u ∈ H
  rep : u ∈ w.W
  leaf : e ∈ t.A
  early : e ∈ t.C.flatten
  edge : e ∈ neighbours u t.G

namespace Mate

theorem unique (m : Mate w H u e) (r : i ∈ w.W) (adj : i ∈ neighbours e t.G) :
    i=u := by
  obtain ⟨D,h,ed⟩ := List.mem_flatten.mp m.early
  have a := t.same_initial h ed (w.earlier m.rep) (adj_symm m.edge)
  have b := t.same_initial h ed (w.earlier r) adj
  exact w.one D h _ a m.rep _ b r

theorem different (m : Mate w H u e) (m' : Mate w H v d) (ne : u ≠ v) : e ≠ d := by
  intro eq
  subst d
  exact ne (m'.unique m.rep (adj_symm m.edge))

theorem side (m : Mate w H u e) (f : Fork t H) : e ∈ f.left ∨ e ∈ f.right :=
  List.mem_append.mp (f.closeH _ m.center _ m.leaf (t.old _ _ m.edge))

end Mate

namespace Fork

variable (f : Fork t H)

def reps (w : Trace t) := meet f.a.flatten w.W

theorem reps_nd (w : Trace t) : (f.reps w).Nodup := meet_nd f.side_nd _

theorem rep_in (m : i ∈ f.reps w) : i ∈ f.zone :=
  List.mem_append_right _ (List.mem_append_left _ (mem_meet.mp m).1)

theorem rep_trace (m : i ∈ f.reps w) : i ∈ w.W := (mem_meet.mp m).2

theorem rep_fresh (m : i ∈ H) : i ∉ f.reps w :=
  fun q => f.colors_apart.before _ m (mem_meet.mp q).1

theorem rep_avoid (w : Trace t) : Avoid (f.reps w) t.A :=
  fun _ m => t.terminal.2.2.symm _ (w.later (f.rep_trace m))

theorem same_side_false (two : 2 ≤ (meet H w.W).length)
    (a : Mate w H u e) (b : Mate w H v d) (ne : u ≠ v)
    (p : e ∈ f.left) (q : d ∈ f.left) : False := by
  have ed := a.different b ne
  have pair : [e,d] ⊆ t.A := by simp [a.leaf,b.leaf]
  have one : [e,d] ⊆ t.C.flatten := by simp [a.early,b.early]
  have sub : f.reps w ⊆ w.W := fun _ m => f.rep_trace m
  have inside : [e,d] ⊆ f.left := by simp [p,q]
  have nd := ((f.rep_avoid w).symm.subset pair (List.Subset.refl _)).nd
    (by simp [ed]) (f.reps_nd w)
  have ind : Independent t.G ([e,d]++f.reps w) := by
    apply independent_join (t.stable.subset pair) (w.stable.subset sub)
    intro x m y my z
    simp at m
    rcases m with rfl | rfl
    · exact f.rep_fresh a.center ((a.unique (sub my) z) ▸ my)
    exact f.rep_fresh b.center ((b.unique (sub my) z) ▸ my)
  have hit : Contacts t.G ([e,d]++f.reps w) t.A f.left := by
    intro x m y my z
    rcases List.mem_append.mp m with h | r
    · exact False.elim (t.stable _ (pair h) _ my z)
    exact f.closeL _ (mem_meet.mp r).1 _ my (t.old _ _ z)
  have cover : ∀ x ∈ [e,d]++f.reps w, x ∈ t.A → x ∈ f.left := by
    intro x m ma
    exact inside ((List.mem_append.mp m).resolve_right (fun r => f.rep_avoid w x r ma))
  have bound := t.exchange_inside nd (append_sub one (sub.trans w.earlier)) cover ind hit
  have len : (f.reps w).length=f.a.length := (f.loads w two).2.1
  have s := f.lenL
  rw [List.length_append,len] at bound
  simp only [List.length_cons,List.length_nil] at bound
  omega

theorem mates (w : Trace t) (two : 2 ≤ (meet H w.W).length) :
    ∃ u e v d, Mate w H u e ∧ Mate w H v d ∧ u ≠ v ∧ e ∈ f.left ∧ d ∈ f.right := by
  have nd := meet_nd (member_nd t.terminal.2.1 f.center) w.W
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
    (by omega : 0 < (meet H w.W).length))
  have len := List.length_erase_of_mem mu
  obtain ⟨v,mv⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
    (by omega : 0 < ((meet H w.W).erase u).length))
  obtain ⟨ne,mv⟩ := nd.mem_erase_iff.mp mv
  obtain ⟨uh,uw⟩ := mem_meet.mp mu
  obtain ⟨vh,vw⟩ := mem_meet.mp mv
  obtain ⟨e,ea,ey,eu⟩ := w.mate f.center two uh uw
  obtain ⟨d,da,dy,dv⟩ := w.mate f.center two vh vw
  have a : Mate w H u e := ⟨uh,uw,ea,ey,eu⟩
  have b : Mate w H v d := ⟨vh,vw,da,dy,dv⟩
  rcases a.side f with p | p <;> rcases b.side f with q | q
  · exact False.elim (f.same_side_false two a b (Ne.symm ne) p q)
  · exact ⟨u,e,v,d,a,b,Ne.symm ne,p,q⟩
  · exact ⟨v,d,u,e,b,a,ne,q,p⟩
  exact False.elim (f.swap.same_side_false two a b (Ne.symm ne) p q)

#print axioms mates

end Fork

end HHW.ExactPairs.Rainbow
