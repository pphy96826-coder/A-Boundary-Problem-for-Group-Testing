import Budget.RainbowJointStart

/-!
# Cleaning the terminal partition

Delete offending vertices from the designated set Y. If any extra
incidence or crossing survives elsewhere, at least one full unit of
the budget remains after the deletions and size charges.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (neighbours)
open Stability (slack burden)

variable {K : Graph.Edges} {A X Y F D : Labels}
    {B : Groups} {n r p b k : Nat}

def Spare (F : Labels) (k b : Nat) := 2*F.length+k+2 ≤ 2*b

structure EndGroups (K : Graph.Edges) (A X Y F : Labels) (B : Groups)
    (r p b k : Nat) : Prop where
  chosen : F ⊆ Y
  outside : F ⊆ X
  paid : 2*F.length+k ≤ 2*b
  flat : B.flatten ⊆ X
  retain : minus X F ⊆ B.flatten
  length : B.length=r
  nodup : B.flatten.Nodup
  many : ∀ H ∈ B, 2 ≤ H.length
  small : ∀ H ∈ B, 2*H.length ≤ 2*p+2+k
  upper : ∀ v ∈ B.flatten, 2 < (contacts K A v).length → v ∉ Y ∧ Spare F k b
  apart : ∀ I ∈ B, ∀ J ∈ B, I ≠ J →
    ∀ u ∈ I, ∀ v ∈ J, v ∈ neighbours u K → u ∉ Y ∧ Spare F k b

private theorem meet_gap (X Y : Labels) :
    (meet X Y).length ≤ X.length ∧
    (∀ v ∈ X, v ∉ Y → (meet X Y).length < X.length) := by
  have split := (List.filter_append_perm (fun v => decide (v ∈ Y)) X).length_eq
  rw [List.length_append] at split
  change (meet X Y).length+(minus X Y).length=X.length at split
  refine ⟨by omega,?_⟩
  intro v vx vy
  have := List.length_pos_of_mem (mem_minus.mpr ⟨vx,vy⟩)
  omega

theorem Isolated.finish (l : Isolated n r K A X [])
    (simple : ∀ u, (neighbours u K).Nodup)
    (room : b+2 ≤ p)
    (cap : 2*K.length+r*(p*(p+1)) ≤ 2*(X.length*(p+2)+b)) (Y : Labels) :
    ∃ F B k, EndGroups K A X Y F B r p b k := by
  let D := crowded (contacts K A) X
  have bound : slack K X r p+2*D.length ≤ 2*b := l.energy (by simpa using cap)
  obtain ⟨B,t⟩ := Stability.stable (q:=p) l.loopless simple l.nd.2.1 l.inside (by omega)
  obtain ⟨U,sub,price,cut⟩ := t.cut l.nd.2.1 Y
  let F := meet U X ++ meet D Y
  have m := meet_gap U X
  have c := meet_gap D Y
  have len : F.length=(meet U X).length+(meet D Y).length := List.length_append ..
  have paid : 2*F.length+burden p B ≤ 2*b := by omega
  have out : F ⊆ X := fun _ u => (List.mem_append.mp u).elim
    (fun a => (mem_meet.mp a).2) (fun a => (crowded_mem.mp (mem_meet.mp a).1).1)
  have part : (dropSet F B).flatten.Perm (minus X F) := by
    rw [dropSet_flat]
    exact List.Perm.filter _ t.perm
  have clean := t.perm.nodup_iff.mpr l.nd.2.1
  refine ⟨F,dropSet F B,burden p B,fun _ u => (List.mem_append.mp u).elim
    (fun a => sub (mem_meet.mp a).1) (fun a => (mem_meet.mp a).2),out,paid,
    fun _ u => (mem_minus.mp (part.subset u)).1,part.symm.subset,
    (dropSet_length F B).trans t.count,part.nodup_iff.mpr (List.Pairwise.filter _ l.nd.2.1),
    ?_,fun _ h => (dropSet_limits clean F p h).2,?_,?_⟩
  · intro H h
    have := dropSet_limits clean F p h
    omega
  · intro v vm high
    obtain ⟨vx,vf⟩ := mem_minus.mp (part.subset vm)
    have vd : v ∈ D := crowded_mem.mpr ⟨vx,high⟩
    have vy : v ∉ Y := fun a => vf (List.mem_append_right _ (mem_meet.mpr ⟨vd,a⟩))
    have := c.2 _ vd vy
    exact ⟨vy,by unfold Spare; omega⟩
  intro I i J j diff u ui v vj adj
  obtain ⟨H,h,rfl⟩ := List.mem_map.mp i
  obtain ⟨R,y,rfl⟩ := List.mem_map.mp j
  have ne : H ≠ R := fun eq => diff (congrArg (fun W => minus W F) eq)
  obtain ⟨uh,uf⟩ := mem_minus.mp ui
  obtain ⟨vr,vf⟩ := mem_minus.mp vj
  have uu : u ∉ U := fun a => uf (List.mem_append_left _
    (mem_meet.mpr ⟨a,t.perm.subset (group_mem h uh)⟩))
  have vu : v ∉ U := fun a => vf (List.mem_append_left _
    (mem_meet.mpr ⟨a,t.perm.subset (group_mem y vr)⟩))
  obtain ⟨uy,_,less⟩ := ((cut _ h _ y ne _ uh _ vr adj).resolve_left uu).resolve_left vu
  exact ⟨uy,by unfold Spare; omega⟩

theorem EndGroups.scene (t : EndGroups K A X Y F B r p b k)
    (l : Isolated n r K A X []) (tight : ¬Spare F k b) :
    Scene K (contacts K A) A B := by
  have dis := l.nd.2.2.subset (List.Subset.refl _) t.flat
  refine ⟨⟨dis.nd l.nd.1 t.nodup,t.many,?_⟩,l.loopless,l.labels,
    fun _ _ _ m => (mem_contacts.mp m).2,fun _ _ _ m e => mem_contacts.mpr ⟨e,m⟩,
    fun _ i _ j ne _ u _ v e => tight (t.apart _ i _ j ne _ u _ v e).2⟩
  intro v vm
  have lo := l.at_least_two (t.flat vm)
  have up := Nat.le_of_not_gt (fun big => tight (t.upper _ vm big).2)
  cases eq : contacts K A v with
  | nil => simp [eq] at lo
  | cons u T =>
    rw [eq,List.length_cons] at lo up
    obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp (by omega : T.length=1)
    exact .inr ⟨u,w,rfl⟩

#print axioms Isolated.finish

end HHW.ExactPairs.Rainbow
