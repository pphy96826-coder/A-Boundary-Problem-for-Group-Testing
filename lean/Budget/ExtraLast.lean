import Budget.ExtraPrefix

/-!
# Necessary capacity of independent groups with one large test

If the last large test must save a positive amount z, all but one
tested group must leave more than z labels untested. The per-group
positive parts give a necessary condition that is stable under early
small tests.
-/

namespace HHW.Budget.Extra

open Equal
open Lower (Touch Valid avoid)
open Marked (effective sizes)

variable {h : Nat} {U p r Q : List Nat} {R : List (List Nat)} {z : Int}

private theorem tested (Q p : List Nat) (R : List (List Nat)) :
    (effective (p::R).flatten Q).length =
      (effective p Q).length+(effective R.flatten Q).length := by
  rw [List.flatten_cons, effective,List.filter_append,List.length_append]
  rfl

private theorem tail_sum (more : ∀ p ∈ R, Touch Q p → z < (avoid p Q).length) :
    ((effective R.flatten Q).length : Int) ≤ capacity (z+1) R := by
  induction R with
  | nil => simp [capacity,effective]
  | cons p R ih =>
    have tail := ih (fun p hp => more p (.tail _ hp))
    rw [tested,capacity]
    by_cases hit : Touch Q p
    · have div := sizes p Q
      have len := more p List.mem_cons_self hit
      omega
    · have := inactive hit
      omega

private theorem prefix_sum (w : Family U R)
    (low : ∀ p ∈ R, Touch Q p → z ≤ (avoid p Q).length+(if (effective p Q).length=1 then 1 else 0))
    (single : ∀ p ∈ R, ∀ r ∈ R, Touch Q p → Touch Q r →
      ((avoid p Q).length : Int) ≤ z → ((avoid r Q).length : Int) ≤ z → p=r) :
    ((effective R.flatten Q).length : Int) ≤ 1+capacity (z+1) R := by
  induction R with
  | nil => simp [capacity,effective]
  | cons p R ih =>
    have tail := ih w.tail (fun r hr => low r (.tail _ hr))
      (fun r hr t ht => single r (.tail _ hr) t (.tail _ ht))
    rw [tested,capacity]
    by_cases hit : Touch Q p
    · have div := sizes p Q
      have len := low p List.mem_cons_self hit
      by_cases close : ((avoid p Q).length : Int) ≤ z
      · have more : ∀ r ∈ R, Touch Q r → z < (avoid r Q).length := by
          intro r hr tr
          apply Int.lt_of_not_ge
          intro bad
          have eq := single p List.mem_cons_self r (.tail _ hr) hit tr close bad
          subst r
          obtain ⟨a,ap,_⟩ := hit
          exact w.fresh ap (List.mem_flatten.mpr ⟨p,hr,ap⟩)
        have := tail_sum more
        split at len <;> omega
      omega
    · have := inactive hit
      omega

theorem final_test (w : Family U R) (gap : 2*h+4 ≤ R.flatten.length)
    (no : Tree 0 h (fun X => Good U 0 R (fun _ => True) X ∧ ¬ Touch Q X))
    (yes : Tree 0 h (Good U 0 R (Touch Q))) :
    (R.flatten.length : Int)-2*h ≤ 1+capacity (R.flatten.length-2*(h : Int)+1) R := by
  let z := (R.flatten.length : Int)-2*h
  have low : ∀ p ∈ R, Touch Q p → z ≤ (avoid p Q).length+(if (effective p Q).length=1 then 1 else 0) := by
    intro p hp hit
    have pay := prefix_bound w hp hit yes
    unfold z
    split at pay <;> split <;> omega
  have cap := prefix_sum w low (fun p hp r hr tp tr sp sr =>
    unique_short w yes gap hp hr tp tr (by unfold z at sp; omega) (by unfold z at sr; omega))
  have safe : ∀ p ∈ R, 2 ≤ (avoid p Q).length := by
    intro p hp
    by_cases hit : Touch Q p
    · have len := low p hp hit
      unfold z at len
      split at len <;> omega
    have ne := inactive hit
    have div := sizes p Q
    have len := w.size p hp
    omega
  obtain ⟨f,t⟩ := choose_cut w safe no
  have bound := terminal f (t.mono (fun _ hx => ⟨hx,trivial⟩))
  rw [clip_flat] at bound
  have div := sizes R.flatten Q
  unfold z at cap
  omega

private theorem final_aux (w : Family U R) (gap : 2*h+2 ≤ R.flatten.length)
    (t : Tree 1 h (Good U 0 R (fun _ => True))) :
    (R.flatten.length : Int)-2*h+2 ≤ 1+capacity (R.flatten.length-2*(h : Int)+3) R := by
  induction h generalizing U R with
  | zero =>
    have plain : Solve 0 0 U (0+R.length) R := by
      cases t with
      | leaf one => exact .leaf (fun X Y hx hy => one X Y ⟨hx,trivial⟩ ⟨hy,trivial⟩)
    have := terminal w plain
    omega
  | succ h ih =>
    obtain ⟨b,q,le,kind,no,yes⟩ := ask t
    rcases kind with size | cost
    · obtain ⟨V,S,f,_,_,_,charge,ch,u⟩ := small w (fun _ _ _ => trivial) size no yes
      have child := ih f (by omega) (u.weaken le)
      have shift := capacity_anti
        (by omega : (R.flatten.length : Int)-2*(h+1 : Nat)+3 ≤ S.flatten.length-2*(h : Int)+3) S
      have shrink := ch.price ((R.flatten.length : Int)-2*(h+1 : Nat)+3)
      omega
    have bz : b=0 := by omega
    subst b
    have pos : Tree 0 h (Good U 0 R (Touch q)) :=
      yes.mono (fun _ hx => ⟨⟨hx.1,trivial⟩,hx.2⟩)
    have cap := final_test w (by omega) no pos
    have eq : (R.flatten.length : Int)-2*(h+1 : Nat)+3 = R.flatten.length-2*(h : Int)+1 := by omega
    rw [eq]
    omega

/-- One remaining large test for otherwise independent groups. -/
theorem final_lower (w : Family U R) (gap : 2*h+2 ≤ R.flatten.length)
    (t : Solve 1 h U (0+R.length) R) :
    (R.flatten.length : Int)-2*h+2 ≤ 1+capacity (R.flatten.length-2*(h : Int)+3) R :=
  final_aux w gap (Tree.mono t (fun _ hx => hx.1))

#print axioms unique_short
#print axioms final_lower

end HHW.Budget.Extra
