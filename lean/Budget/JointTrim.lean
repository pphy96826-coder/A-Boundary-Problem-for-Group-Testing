import ShrinkPool
import Budget.JointUnit

/-!
On a feasible path every effective negative large query finds at least
three new good items. We shorten a query if it would use all the
remaining goods on a negative branch. This yields a bound on
the total allowance from the positive allowance and the number of goods.
The determining boundary makes the bound uniform in the population size.
-/
namespace HHW.Budget
open HHW.Lower (Valid Touch)
variable {w b z n d h r c : Nat} {P : List Nat → Prop}

namespace JointTree

private theorem divided (U q : List Nat) :
    (U.filter (fun i => q.contains i)).length +
    (U.filter (fun i => !(q.contains i))).length = U.length := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
    cases eq : q.contains x <;> simp only [List.filter,eq,Bool.not_false,Bool.not_true,List.length_cons] <;> omega

/-- Remove all labels outside the surviving universe before querying. -/
theorem effective (hw : 2 ≤ w) (t : JointTree w b z h P) {U : List Nat}
    (hu : U.Nodup) (fit : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = d) :
    JointTree (min w (max 1 (U.length-d-1))) (min b (z+(U.length-d-1)/3)) z h P := by
  induction t generalizing U with
  | leaf one => exact .leaf one
  | @ask k z c r h P q width cost pos small no yes ihN ihY =>
    let S := U.filter (fun i => q.contains i)
    let V := U.filter (fun i => !(q.contains i))
    have nd : S.Nodup := hu.sublist (List.filter_sublist ..)
    have sub : S ⊆ q := fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2
    have ls := nd.length_le_of_subset sub
    have eq : ∀ X, P X → (Touch S X ↔ Touch q X) := by
      intro X hx
      constructor
      · rintro ⟨i,ix,iq⟩
        exact ⟨i,ix,sub iq⟩
      · rintro ⟨i,ix,iq⟩
        exact ⟨i,ix,List.mem_filter.mpr ⟨(fit X hx).2.1 ix,List.contains_iff_mem.mpr iq⟩⟩
    have fitN : ∀ X, P X ∧ ¬Touch q X → X.Nodup ∧ X ⊆ V ∧ X.length = d := by
      rintro X ⟨hx,miss⟩
      obtain ⟨nx,inc,len⟩ := fit X hx
      refine ⟨nx,?_,len⟩
      intro i ix
      have out : i ∉ q := fun hit => miss ⟨i,ix,hit⟩
      exact List.mem_filter.mpr ⟨inc ix,by simp [out]⟩
    have balance : S.length + V.length = U.length := divided U q
    have fitY : ∀ X, P X ∧ Touch q X → X.Nodup ∧ X ⊆ U ∧ X.length = d :=
      fun X hx => fit X hx.1
    have step : S.length ≤ 2 ∨ c < k ∧ r < z := small.imp_left (Nat.le_trans ls ·)
    have moreY := ihY hu fitY
    by_cases hit : ∃ X, P X ∧ ¬Touch q X
    case neg =>
      have posOnly := moreY.mono (Q := P) (fun X p => ⟨p,Classical.byContradiction
        (fun miss => hit ⟨X,p,miss⟩)⟩)
      exact (posOnly.expand (by omega) pos (Nat.le_refl _)).lift (by omega)
    obtain ⟨X,hx⟩ := hit
    obtain ⟨nx,inc,len⟩ := fitN X hx
    have valid := nx.length_le_of_subset inc
    let cost' := min c (z+(U.length-d-1)/3 - (if S.length ≤ 2 then 0 else 1))
    have pay : cost' ≤ min k (z+(U.length-d-1)/3) := by unfold cost'; split <;> omega
    have reduced : S.length ≤ 2 ∨ cost' < min k (z+(U.length-d-1)/3) ∧ r < z := by
      unfold cost'; split <;> omega
    have finalY := moreY.expand (b := cost') (by unfold cost'; split <;> omega)
      (Nat.le_refl _) (Nat.le_refl _)
    by_cases full : S.length+d = U.length ∧ 2 ≤ S.length
    · have source : HHW.Lower.Tree h (fun X => P X ∧ Touch S X) :=
        (yes.mono (fun X p => ⟨p.1,(eq X p.1).mp p.2⟩)).toCapped.forget.forget
      obtain ⟨i,hi,neg⟩ := ShrinkPool.shrink_capped hu nd (List.filter_sublist ..).subset
        full.1 full.2 fit source
      have sz := List.length_erase_of_mem hi
      refine .ask (c := cost') (r := r) (S.erase i) (by omega) pay pos
        (reduced.imp_left (by omega)) ((JointTree.ofCapped neg (Nat.zero_le _)).expand (by omega) (Nat.le_refl _) (by omega)) ?_
      apply finalY.mono
      rintro Y ⟨p,j,jy,js⟩
      exact ⟨p,j,jy,sub (List.erase_subset js)⟩
    · refine .ask (c := cost') (r := r) S (by omega) pay pos reduced ?_ ?_
      · have more := ihN (U := V) (hu.sublist (List.filter_sublist ..)) fitN
        exact (more.expand (by unfold cost'; split <;> omega)
          (Nat.le_refl _) (by omega)).mono (fun X p => ⟨p.1,mt (eq X p.1).mpr p.2⟩)
      · exact finalY.mono (fun X p => ⟨p.1,(eq X p.1).mp p.2⟩)

/-- A finite tree has some finite width. Its height bounds either count. -/
theorem of_lower (t : HHW.Lower.Tree h P) :
    ∃ w, 2 ≤ w ∧ JointTree w h h h P := by
  induction t with
  | leaf one => exact ⟨2,by decide,.leaf one⟩
  | @ask h P q _ _ left right =>
    obtain ⟨v,_,no⟩ := left
    obtain ⟨u,_,yes⟩ := right
    refine ⟨max 2 (max q.length (max u v)),by omega,?_⟩
    exact .ask (c := h) (r := h) q (by omega) (by omega) (by omega) (.inr (by omega))
      (no.expand (by omega) (by omega) (by omega))
      (yes.expand (by omega) (by omega) (by omega))

end JointTree

private theorem singleton_cost (t : CappedTree 1 b h P) : CappedTree 1 0 h P := by
  induction t with
  | leaf one => exact .leaf one
  | ask q size _ _ _ _ no yes => exact .ask q size (Nat.le_refl _) (.inl (by omega)) no yes

/-- Any uniform family with g good items admits an optimal tree
    using only pools of size at most max(1,g−1). -/
theorem shrink_to_goods {U : List Nat} (hu : U.Nodup)
    (fit : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length = d) (t : HHW.Lower.Tree h P) :
    CappedTree (max 1 (U.length-d-1)) h h P := by
  obtain ⟨_,hw,v⟩ := JointTree.of_lower t
  exact (JointTree.effective hw v hu fit).toCapped.expand (by omega) (by omega)

/-- For arbitrary side information with two good items every height
    attainable by OR tests is attainable by singletons. -/
theorem singletons_of_two {U : List Nat} (hu : U.Nodup)
    (fit : ∀ X, P X → X.Nodup ∧ X ⊆ U ∧ X.length+2 = U.length) (t : HHW.Lower.Tree h P) :
    CappedTree 1 0 h P := by
  have s := shrink_to_goods (d := U.length-2) hu (P := P)
    (fun X hx => ⟨(fit X hx).1, (fit X hx).2.1, by have := (fit X hx).2.2; omega⟩) t
  rw [show max 1 (U.length-(U.length-2)-1) = 1 by omega] at s
  exact singleton_cost s

namespace Joint

theorem effective (hw : 2 ≤ w) (t : Joint w b z n d h) :
    Joint (min w (max 1 (n-d-1))) (min b (z+(n-d-1)/3)) z n d h := by
  unfold Joint at *
  simpa only [List.length_range] using JointTree.effective hw t List.nodup_range
    (d := d) (fun _ p => ⟨p.1,p.2.1,p.2.2.1⟩)

/-- In the finite region there are at most 2r good items. -/
theorem Zone.effective (hw : 2 ≤ w) (hr : 1 ≤ r)
    (zone : Zone (min w (max 2 (2*r-1))) (min b (z+(2*r-1)/3)) z r c) :
    Zone w b z r c := by
  intro n d hd dr dn near s
  apply zone hd dr dn near
  exact JointTree.expand (s.effective hw) (by omega) (by omega) (by omega)

/-- A uniform bound on the total number of large tests for every d
    exceeding the smaller allowance. -/
theorem truncate_effective (hw : 2 ≤ w) (less : min b z < d) (dn : d < n) :
    Joint w b z n d h ↔
    Joint (min w (max 2 (2*min b z+1))) (min b (min b z + (2*min b z+1)/3))
      (min b z) n d h := by
  let r := min b z + 1
  have width : 2 ≤ min w (max 2 (2*r-1)) := by omega
  rw [show 2*min b z+1 = 2*r-1 by omega]
  constructor
  · intro t
    obtain ⟨k,s⟩ := exists_last (min w (max 2 (2*r-1))) (min b (min b z + (2*r-1)/3))
      (min b z) r width (by omega)
    have zone : Zone w b (min b z) r (3*r-k) := Zone.effective hw (by omega) (s.zone width)
    have bound := Zone.lower zone (Nat.le_refl _) (by omega) less dn t.limit
    exact (s.upper width less).lift bound
  · intro t
    exact JointTree.expand t (Nat.min_le_left _ _) (Nat.min_le_right _ _) (Nat.min_le_left _ _)

end Joint

theorem positive_effective (zd : z < d) (dn : d < n) :
    PositiveOnly z n d h ↔ Joint (max 2 (2*z+1)) (z + (2*z+1)/3) z n d h := by
  constructor
  · intro yes
    obtain ⟨w, hw, t⟩ := yes.joint
    have u := (Joint.truncate_effective hw (by omega) dn).mp t
    exact JointTree.expand u (by omega) (by omega) (by omega)
  · exact Joint.positive_only

#print axioms shrink_to_goods
#print axioms singletons_of_two
#print axioms JointTree.effective
#print axioms Joint.effective
#print axioms Joint.truncate_effective
#print axioms positive_effective
end HHW.Budget
