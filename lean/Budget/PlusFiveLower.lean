import Budget.PlusFiveCount
import Budget.PlusFiveCriterion
import Budget.ExtraMove

/-!
# The population 3d+5 at a budget of d large tests

Until the first saving at budget d−1 on 3d items, score five is rigid.
We restrict each new large positive query to exactly four fresh items.
The one-extra-defective layer reached after the final such restriction
has too many inputs for its height.
-/

namespace HHW.Budget.Equal.PlusFive

open Lower (Touch Valid avoid)
open Marked (effective sizes)

variable {a b d h n : Nat} {U V q p : List Nat} {R S : List (List Nat)}

private theorem small_step (w : Family U R) (cap : ∀ p ∈ R, p.length ≤ 4)
    (size : q.length ≤ 2)
    (no : Tree b h (fun X => Valid U (d+R.length) R X ∧ ¬ Touch q X))
    (yes : Tree b h (fun X => Valid U (d+R.length) R X ∧ Touch q X)) :
    ∃ V S, Family V S ∧ S.length ≤ R.length ∧ U.length ≤ V.length+2 ∧
      U.length+R.length ≤ V.length+S.length+2 ∧ R.flatten.length ≤ S.flatten.length+2 ∧
      (∀ p ∈ S, p.length ≤ 4) ∧ Solve b h V (d+S.length) S := by
  obtain ⟨V,S,v,m,l,sum,weight,change,s⟩ := Extra.small (d := d) (P := fun _ => True) w
    (fun _ _ _ => True.intro) size
    (no.mono (fun _ hx => ⟨hx.1.1,hx.2⟩)) (yes.mono (fun _ hx => ⟨hx.1.1,hx.2⟩))
  refine ⟨V,S,v,m,l,sum,weight,?_,s.mono (fun _ hx => ⟨hx,True.intro⟩)⟩
  intro p hp
  obtain ⟨r,hr,len⟩ := change.smaller p hp
  exact Nat.le_trans len (cap r hr)

private theorem new_four (w : Family U R) (cap : ∀ p ∈ R, p.length ≤ 4)
    (lt : d+R.length < U.length) (short : h+1+2 ≤ U.length)
    (score : 5+2*(h+1) ≤ U.length+R.length+3*d)
    (high : 3*d+R.length ≤ h+1) (zero : gamma d = 0) (bd : b < d)
    (no : Tree b h (fun X => Valid U (d+R.length) R X ∧ ¬ Touch q X))
    (yes : Tree b h (fun X => Valid U (d+R.length) R X ∧ Touch q X)) :
    ∃ S, Family U S ∧ S.length = R.length+1 ∧ S.flatten.length = R.flatten.length+4 ∧
      (∀ p ∈ S, p.length ≤ 4) ∧ (∃ p ∈ S, p.length = 4) ∧
      Solve (d-1) h U (d-1+S.length) S := by
  have free : ¬ Touch q R.flatten := by
    rintro ⟨a,af,aq⟩
    obtain ⟨p,hp,ap⟩ := List.mem_flatten.mp af
    obtain ⟨V,S,v,lv,ls,_,s⟩ := resolve w hp ⟨a,ap,aq⟩ yes
    obtain ⟨cost,compressed⟩ := v.compress (by omega) s
    have := previous bd (by omega) compressed
    omega
  have wide : 4 ≤ (effective U q).length := by
    apply Nat.le_of_not_gt
    intro bad
    have count := sizes U q
    obtain ⟨cost,compressed⟩ := (w.negative free).compress (by omega) (miss no)
    have := previous bd (by omega) compressed
    omega
  let r := (effective U q).take 4
  have len : r.length = 4 := by simp [r,Nat.min_eq_left wide]
  have rsub : r.Sublist U := (List.take_sublist ..).trans (List.filter_sublist ..)
  have sub : r ⊆ q := (List.take_subset ..).trans effective_sub
  have disjoint : ¬ Touch r R.flatten := by
    rintro ⟨i,ir,iq⟩
    exact free ⟨i,ir,sub iq⟩
  refine ⟨r :: R,w.insert (w.unique.sublist rsub) (by omega) rsub.subset disjoint,
    rfl,?_,?_,⟨r,List.mem_cons_self,len⟩,?_⟩
  · rw [List.flatten_cons,List.length_append]
    omega
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | mem
    · exact Nat.le_of_eq len
    · exact cap p mem
  · apply Tree.weaken _ (by omega : b ≤ d-1)
    apply yes.mono
    rintro X ⟨nx,sx,lx,hit⟩
    obtain ⟨i,ix,iq⟩ := hit _ List.mem_cons_self
    rw [List.length_cons] at lx
    exact ⟨⟨nx,sx,by omega,fun p hp => hit _ (.tail _ hp)⟩,i,ix,sub iq⟩

/-- Score five is inconsistent with a tight marked-size account when
there are at least two additional defectives. -/
theorem obstruction (zone : Zone (d-1) d 0) (w : Family U R)
    (cap : ∀ p ∈ R, p.length ≤ 4) (hd : 2 ≤ d)
    (lt : d+R.length < U.length) (short : h+2 ≤ U.length)
    (score : 5+2*h ≤ U.length+R.length+3*d)
    (weight : 2*h ≤ R.flatten.length + 6*d) (t : Solve d h U (d+R.length) R) : False := by
  induction h generalizing d U R with
  | zero =>
    obtain ⟨cost,s⟩ := w.compress lt t
    have := twice_bad (by omega) (by omega) s
    omega
  | succ h ih =>
    have accountBound := account (criterion zone) w (Nat.le_refl _)
      (.inr ⟨lt,short,score⟩) t
    have empty (i : Nat) : total (fun _ => 0) i = 0 := by
      induction i with
      | zero => rfl
      | succ i prev => rw [total,prev]
    rw [empty, Nat.mul_comm d] at accountBound
    have lower := (show Family R.flatten R from
      ⟨w.apart,w.apart,List.Subset.refl _,w.size⟩).card
    have high : 3*d+R.length ≤ h+1 := by omega
    obtain ⟨b,q,le,small,no,yes⟩ := ask t
    rcases small with size | bd
    · obtain ⟨V,S,v,count,items,combined,charge,keep,s⟩ := small_step w cap size no yes
      exact ih zone v keep hd (by omega) (by omega) (by omega) (by omega) (Tree.weaken s le)
    · obtain ⟨S,v,count,charge,keep,four,s⟩ :=
        new_four w cap lt short score high (no_deficit (by omega) zone) bd no yes
      by_cases last : d = 2
      · subst d
        exact last_layer v keep four (by omega) (by omega) s
      · exact ih (before (by omega) (by omega : d-1 ≤ d) zone) v keep (by omega)
          (by omega) (by omega) (by omega) (by omega) s

/-- At 3d+5, saving a test over the pair strategy with at most d
large queries requires a saving at 3d with at most d−1 large queries. -/
theorem implies_boundary (hd : 2 ≤ d) (t : Solvable d (3*d+5) d (3*d)) :
    Solvable (d-1) (3*d) d (3*d-2) := by
  apply Classical.byContradiction
  intro no
  have w : Family (List.range (3*d+5)) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  exact obstruction (zone_of_boundary (by omega) no) w (by simp) hd
    (by simp; omega) (by simp) (by simp; omega) (by simp; omega) t

theorem exact_iff (hd : 2 ≤ d) (no : ¬ Solvable (d-1) (3*d) d (3*d-2)) :
    Solvable d (3*d+5) d h ↔ 3*d+1 ≤ h := by
  constructor
  · intro t
    apply Nat.le_of_not_gt
    intro low
    exact no (implies_boundary hd (t.lift (by omega)))
  · intro le
    exact (pair_upper d (by omega : 1 ≤ d) (by omega : d < 3*d+5)).lift (by omega)

theorem through_eight (hd : 2 ≤ d) (le : d ≤ 8) :
    Solvable d (3*d+5) d h ↔ 3*d+1 ≤ h := by
  apply exact_iff hd
  intro bad
  have bound := previous (by omega) (by omega) bad
  rw [gamma_zero (by omega) le] at bound
  omega

#print axioms obstruction
#print axioms implies_boundary
#print axioms exact_iff
#print axioms through_eight

end HHW.Budget.Equal.PlusFive
