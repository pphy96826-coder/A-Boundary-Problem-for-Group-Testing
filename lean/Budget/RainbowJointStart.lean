import Budget.RainbowOmit

/-!
# Early clique support with an arbitrary small excess

Removing endpoints of exceptional edges can be restricted to vertices
outside the terminal independent set. The zero-excess case remembers
the common contact of every group containing a private vertex.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (degree total neighbours Independent)
open Stability (slack incidences burden)

variable {G : Graph.Edges} {N : Neighbors} {L X A T F : Labels}
    {C : Groups} {n r d h q g a u : Nat}

def crowded (N : Neighbors) (X : Labels) := X.filter (fun v => decide (2 < (N v).length))

theorem crowded_mem : u ∈ crowded N X ↔ u ∈ X ∧ 2 < (N u).length := by
  simp [crowded]

private theorem excess (live : ∀ x ∈ X, 1 ≤ (N x).length) :
    2*X.length + (crowded N X).length ≤ total X (fun x => (N x).length) + (priv N X).length := by
  induction X with
  | nil => simp [total,priv,crowded]
  | cons x X ih =>
    have low := ih (fun y m => live _ (.tail _ m))
    have pos := live x (.head _)
    have sum : total (x::X) (fun y => (N y).length) =
        (N x).length + total X (fun y => (N y).length) := rfl
    rw [sum,List.length_cons]
    by_cases one : (N x).length=1 <;> by_cases big : 2 < (N x).length <;>
      simp [priv,crowded,big,one] at low ⊢ <;> omega

theorem Isolated.energy (e : Isolated n r G L X T)
    (cap : 2*G.length + 2*T.length + r*(q*(q+1)) ≤ 2*(X.length*(q+2)+a)) :
    slack G X r q + 2*(crowded (contacts G L) X).length ≤ 2*a := by
  obtain ⟨_,nx,dis⟩ := e.nd
  have pnd : (priv (contacts G L) X).Nodup := List.Pairwise.filter _ nx
  have short := pnd.length_le_of_subset e.marked
  have tur := Graph.turan e.loopless nx e.inside q
  have inc := Graph.incidence e.loopless nx dis.symm
  have low := excess (N:=contacts G L) (fun y m => e.live (x:=y) m)
  change _ ≤ total X (degree G L) + _ at low
  rw [Nat.mul_add X.length q 2] at cap
  unfold slack incidences
  omega

structure Start (G : Graph.Edges) (n g q a : Nat) (L A : Labels) (C : Groups) : Prop where
  early : Initial G L C
  first : L++C.flatten ⊆ List.range n
  retain : A ⊆ L++C.flatten
  len : L.length=g+1
  size : C.length=g
  width : Spread C q a
  complete : ∀ I ∈ C, Near.Complete G I
  live : ∀ y ∈ C.flatten, 1 ≤ (contacts G L y).length
  regular : a=0 → ∀ I ∈ C, priv (contacts G L) I ≠ [] → Shared (contacts G L) I

theorem Critical.start (s : Critical n d h) (hd : 1 ≤ d) (hg : 1 ≤ g)
    (sz : n=d+g) (hq : 3 ≤ q) (room : a+2 ≤ q)
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2+a))
    (dom : A ⊆ List.range n) (stable : Independent s.G A) :
    ∃ L C, Start s.G n g q a L A C := by
  by_cases zero : a=0
  · subst a
    obtain ⟨L,C,f⟩ := s.front hd hg sz (by omega : 2 ≤ q) (by simpa using ecap)
    have wide : Wide C := fun _ m => Nat.le_trans hq (f.lower _ m)
    refine ⟨L,C,f.scene.initial,f.first.subset,dom.trans f.first.symm.subset,f.size,
      f.length,⟨f.lower,?_⟩,f.complete,f.live,fun _ _ m p => f.regular _ m p (.inr wide)⟩
    intro I i J j _
    have := f.lower _ i
    have := f.lower _ j
    omega
  obtain ⟨L,X,T,e,xsize,cost⟩ := s.early_isolated hd hg sz
  have early := s.early
  have cap : 2*s.G.length + 2*T.length + g*(q*(q+1)) ≤ 2*(X.length*(q+2)+a) := by
    rw [xsize]
    omega
  have bound := e.energy cap
  obtain ⟨C,t⟩ := Stability.stable (q:=q) s.loopG s.simpleG e.nd.2.1 e.inside (by omega)
  obtain ⟨F,sub,yield,cut⟩ := t.cut e.nd.2.1 (minus X A)
  have first := (List.Perm.append_left L t.perm).trans e.partition
  have clean := first.nodup_iff.mpr List.nodup_range
  have width := spread_after (q:=q) (a:=a) (F:=F) (nodup_split clean).2.1 (by omega)
  have retain : A ⊆ L++(dropSet F C).flatten := by
    intro y ym
    rcases List.mem_append.mp (first.symm.subset (dom ym)) with l | m
    · exact List.mem_append_left _ l
    exact List.mem_append_right _ (dropSet_mem.mpr ⟨m,fun k => (mem_minus.mp (sub k)).2 ym⟩)
  have apart : Near.Between s.G (dropSet F C) := by
    apply dropSet_apart
    intro I i J j ne u ui uf v vj vf adj
    have rem := ((cut _ i _ j ne _ ui _ vj adj).resolve_left uf).resolve_left vf
    have ua : u ∈ A := Classical.byContradiction
      (fun out => rem.1 (mem_minus.mpr ⟨t.perm.subset (group_mem i ui),out⟩))
    have va : v ∈ A := Classical.byContradiction
      (fun out => rem.2.1 (mem_minus.mpr ⟨t.perm.subset (group_mem j vj),out⟩))
    exact stable _ ua _ va adj
  have inc : L++(dropSet F C).flatten ⊆ L++C.flatten :=
    fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun k => dropSet_sub _ _ k))
  exact ⟨L,dropSet F C,⟨dropSet_clean clean F,fun _ m => by
    have := width.lower _ m
    omega,s.loopG,e.labels,apart⟩,inc.trans first.subset,retain,e.size,
    (dropSet_length F C).trans t.count,width,dropSet_complete t.cliques F,
    fun _ m => e.live (t.perm.subset (dropSet_sub _ _ m)),fun eq => False.elim (zero eq)⟩

#print axioms Critical.start

end HHW.ExactPairs.Rainbow
