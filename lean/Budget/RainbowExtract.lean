import Budget.RainbowPathBase
import Budget.RainbowContacts

/-!
# The two isolating certificates on one positive path

In the earlier graph a list of marks is supplied by the continuation
tree above the smaller covers. The terminal graph needs no marks.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent)

variable {n d : Nat} {G : Graph.Edges} {X L : Labels}

private theorem complement (val : Shadow.Family n d G X) :
    let L := minus (List.range n) X
    (L++X).Perm (List.range n) ∧ L.length+d=n ∧ Independent G L := by
  let L := minus (List.range n) X
  have nl : L.Nodup := List.Pairwise.filter _ List.nodup_range
  have dis : Avoid L X := fun _ m => (mem_minus.mp m).2
  have lens := minus_size List.nodup_range val.1.1 val.1.2.1
  rw [List.length_range,val.1.2.2.1] at lens
  refine ⟨(List.perm_ext_iff_of_nodup (dis.nd nl val.1.1) List.nodup_range).mpr ?_,lens,?_⟩
  · intro i
    rw [List.mem_append,mem_minus]
    constructor
    · exact fun e => e.elim (fun m => m.1) (fun m => val.1.2.1 m)
    · intro iu
      by_cases m : i ∈ X
      · exact .inr m
      · exact .inl ⟨iu,m⟩
  · intro i im j jm edge
    have ix := dis _ im
    have jx := dis _ jm
    rcases Graph.adjacent.mp edge with e | e
    · exact (val.2 _ _ e).elim ix jx
    · exact (val.2 _ _ e).elim jx ix

variable {h g : Nat}

theorem Critical.early_isolated (s : Critical n d h) (hd : 1 ≤ d)
    (hg : 1 ≤ g) (sz : n=d+g) :
    ∃ L X T, Isolated n g s.G L X T ∧ X.length=d-1 ∧ T.length+(g+2)/2 ≤ s.rem := by
  have room : ∀ X, Shadow.Family n (d-1) s.G X →
      X.length + ([] : Labels).length + (g+1) ≤ n :=
    fun X hx => by rw [hx.1.2.2.1,List.length_nil]; omega
  have ok : Shadow.Open n [] (Shadow.Family n (d-1) s.G) (Shadow.Family n d s.G) := by
    intro _ hx _ lt out _
    have covered := extend_cover hx lt out
    rw [Nat.sub_add_cancel hd] at covered
    exact covered
  obtain ⟨T,X,val,sub,cost,unique⟩ := Shadow.extract s.tree s.coverG room (by omega) ok
  let L := minus (List.range n) X
  obtain ⟨part,len,ind⟩ := complement val
  change L.length + (d-1) = n at len
  have nl : L.Nodup := List.Pairwise.filter _ List.nodup_range
  have force := s.forced
  rw [show n-d=g by omega] at force
  have root : s.x ∈ L := (force L nl (List.filter_sublist ..).subset ind (by omega)).2.1
  refine ⟨L,X,T,⟨part,by omega,s.loopG,ind,sub,?_,?_,?_⟩,val.1.2.2.1,cost⟩
  · intro W nd dom iw
    by_cases big : g+1 ≤ W.length
    · exact Nat.le_of_eq (force W nd dom iw big).1
    · omega
  · intro W nd wx iw
    apply Nat.le_of_not_gt
    intro big
    have forced := force W nd (wx.trans val.1.2.1) iw big
    exact (mem_minus.mp root).2 (wx forced.2.1)
  · intro W nd dom iw big free
    have forced := force W nd dom iw big
    have fw : Shadow.Family n (d-1) s.G (minus (List.range n) W) :=
      independent_cover s.domG nd dom iw (by rw [forced.1]; omega)
    have marks : T ⊆ minus (List.range n) W :=
      fun _ m => mem_minus.mpr ⟨val.1.2.1 (sub m),free.symm _ m⟩
    have all := unique _ fw marks
    exact fun _ m => mem_minus.mpr ⟨dom m,fun ix => (mem_minus.mp (all ix)).2 m⟩

theorem Critical.late_isolated (s : Critical n d h)
    (hg : 1 ≤ g) (sz : n=d+g) :
    ∃ A X, Isolated n (g-1) s.K A X [] ∧ X.length=d := by
  obtain ⟨X,val,_⟩ := s.coverK
  let A := minus (List.range n) X
  obtain ⟨part,len,ind⟩ := complement val
  change A.length + d = n at len
  have size : A.length=g-1+1 := by omega
  refine ⟨A,X,⟨part,size,s.loopK,ind,List.nil_subset _,?_,?_,?_⟩,val.1.2.2.1⟩
  · intro W nd dom iw
    by_cases big : g ≤ W.length
    · have le := nd.length_le_of_subset (s.unique X val W nd dom iw (by omega))
      exact Nat.le_trans le (Nat.le_of_eq size)
    · omega
  · intro W nd wx iw
    apply Nat.le_of_not_gt
    intro big
    have inside := s.unique X val W nd (wx.trans val.1.2.1) iw (by omega)
    obtain ⟨i,iw'⟩ := List.exists_mem_of_ne_nil W (List.length_pos_iff.mp (by omega))
    exact (mem_minus.mp (inside iw')).2 (wx iw')
  · exact fun W nd dom iw big _ => s.unique X val W nd dom iw (by omega)

#print axioms Critical.early_isolated
#print axioms Critical.late_isolated

end HHW.ExactPairs.Rainbow
