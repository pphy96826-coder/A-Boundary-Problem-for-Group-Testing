import Budget.RainbowHinge
import Budget.RainbowWeighted
import Budget.RainbowCostSplit
import Budget.RainbowOrdinary

/-!
# The uncovered part of the merged class

Let 2 − w be its independence number. The weighted supporting line
at slope floor((m+w)/2) bounds the merged cost for all three values
of w at once. A maximum uncovered set can be added to the unmarked
ordinary representatives and Z, giving the sign of the term a in (3).
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (Independent degree neighbours total)
open Near (Support)
open Stability (incidences)

variable {n g w : Nat} {t : Frame n g} {M : Labels} {R : Groups}

private theorem attained {G : Graph.Edges} {X : Labels} {r : Nat}
    (bound : Support G X r) :
    ∃ W : Labels, W.Nodup ∧ W ⊆ X ∧ Independent G W ∧ Support G X W.length := by
  induction r with
  | zero => exact ⟨[],by simp,List.nil_subset _,by simp [Independent],bound⟩
  | succ r ih =>
    by_cases small : Support G X r
    · exact ih small
    apply Classical.byContradiction
    intro none
    apply small
    intro W nd sub ind
    have hi := bound W nd sub ind
    apply Nat.le_of_not_gt
    intro big
    have eq : W.length = r+1 := by omega
    exact none ⟨W,nd,sub,ind,by rw [eq]; exact bound⟩

theorem central_exists (c : Hinge t M R) : ∃ w, Central t M w := by
  have sub : t.uncovered M ⊆ t.inside M := (List.filter_sublist ..).subset
  have bound : Support t.G (t.uncovered M) 2 :=
    fun _ nd inc ind => c.center _ nd (inc.trans sub) ind
  obtain ⟨W,nd,inc,ind,max⟩ := attained bound
  have size := bound W nd inc ind
  exact ⟨2-W.length,by omega,by rw [show 2-(2-W.length)=W.length by omega]; exact max,
    W,nd,inc,ind,by omega⟩

private theorem covered_count {G : Graph.Edges} {X U Z : Labels}
    (cover : ∀ i ∈ X, degree G Z i=0 → i ∈ U) :
    (minus X U).length ≤ incidences G X Z := by
  induction X with
  | nil => exact Nat.le_refl _
  | cons i X ih =>
    have tail := ih (fun j m => cover j (.tail _ m))
    change _ ≤ degree G Z i + incidences G X Z
    by_cases mem : i ∈ U
    · simp only [minus,List.filter_cons,decide_eq_true mem,Bool.not_true,
        Bool.false_eq_true,if_false] at tail ⊢
      omega
    have pos : degree G Z i ≠ 0 := fun eq => mem (cover _ (.head _) eq)
    simp only [minus,List.filter_cons,decide_eq_false mem,Bool.not_false,if_true,
      List.length_cons] at tail ⊢
    omega

/-- The same weighted inequality suffices for w = 0, 1 and 2. -/
theorem central_floor (c : Hinge t M R) (k : Central t M w) :
    2*S ((t.inside M).length+w) 2 ≤ t.centerCost M := by
  let q := ((t.inside M).length+w)/2
  have sub : t.uncovered M ⊆ t.inside M := (List.filter_sublist ..).subset
  have nd : (t.inside M).Nodup := meet_nd c.clean.1 _
  have cover : (minus (t.inside M) (t.uncovered M)).length ≤
      incidences t.G (t.inside M) t.Z :=
    covered_count (fun _ m eq => List.mem_filter.mpr ⟨m,decide_eq_true eq⟩)
  have line := weighted t.loopless t.simple nd sub c.center k.2.1 q
  have balance := Balance.S_twice (by decide : 1 ≤ 2) ((t.inside M).length+w)
  change 2*S ((t.inside M).length+w) 2+2*q*(q+1)=2*((t.inside M).length+w)*q at balance
  have sum : 2*(2-w)*q+2*w*q = 2*(2*q) := by
    rw [← Nat.add_mul,show 2*(2-w)+2*w = 2*2 by have := k.1; omega,Nat.mul_assoc]
  rw [Nat.mul_assoc 2 q,Marked.slopes,Nat.mul_add 2 (t.inside M).length,
    Nat.add_mul] at balance
  unfold Frame.centerCost incidences
  unfold incidences at cover
  omega

theorem central_count (c : Hinge t M R) (k : Central t M w) :
    t.Z.length ≤ t.ordinaryMarks R+w := by
  obtain ⟨W,nw,sw,iw,lw⟩ := k.2.2
  obtain ⟨V,nv,sv,lv,free,iv⟩ :=
    unmarked_picks (Y:=t.Y) t.loopless c.clean.2.1 c.ordinary_apart t.Z
  have wm : W ⊆ t.inside M := sw.trans (List.filter_sublist ..).subset
  have wc : W++V ⊆ t.Cset := (List.append_subset.mpr
    ⟨wm.trans (List.subset_append_left _ _),sv.trans (List.subset_append_right _ _)⟩).trans
      c.combined.subset
  have left : W ⊆ M := fun _ m => (mem_meet.mp (wm m)).1
  have right : V ⊆ R.flatten := fun _ m => (mem_meet.mp (sv m)).1
  have clean := (c.clean.2.2.subset left right).nd nw nv
  have ind := independent_join iw iv (fun _ m _ h => c.outside _ (left m) _ (right h))
  have miss (i : Nat) (m : i ∈ W++V) : degree t.G t.Z i = 0 := by
    rcases List.mem_append.mp m with h | h
    · exact of_decide_eq_true (List.mem_filter.mp (sw h)).2
    exact free _ h
  have stable : Independent t.G t.Z := t.stable.subset (fun _ m => (mem_meet.mp m).1)
  have both := independent_join stable ind (by
    intro i iz j jv adj
    have pos : 0 < degree t.G t.Z j :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨adj_symm adj,decide_eq_true iz⟩)
    exact Nat.ne_of_gt pos (miss _ jv))
  obtain ⟨nz,_,dis⟩ := nodup_split (t.parts.symm.nodup t.initial.2.1)
  have allClean := (dis.subset (List.Subset.refl _) wc).nd nz clean
  have dom : t.Z++(W++V) ⊆ t.Y :=
    (List.append_subset.mpr ⟨List.subset_append_left _ _,
      wc.trans (List.subset_append_right _ _)⟩).trans t.parts.subset
  have bound := t.support _ allClean dom both
  rw [List.length_append,List.length_append] at bound
  have count := c.count
  unfold Frame.ordinaryMarks
  omega

#print axioms central_exists
#print axioms central_floor
#print axioms central_count

end HHW.ExactPairs.Rainbow.Terminal
