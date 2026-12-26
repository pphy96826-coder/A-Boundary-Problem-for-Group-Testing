import Budget.EqualArithmetic
import Budget.EqualMove

/-!
# Accounting for the size of disjoint positive sets

A tree with one remaining large-test allowance per residual defective
cannot test an already marked item in a large pool when the score is high.
Every new large query must include many fresh labels, because otherwise
its negative branch would violate the exact formula for the smaller budget.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid avoid)
open Marked (effective sizes)

variable {b d h j r : Nat} {U q : List Nat} {R : List (List Nat)} {f : Nat → Nat}

/-- With exactly one defective in every marked set and no large tests
    available, a test can resolve at most two units of marked size. -/
theorem terminal (w : Family U R) (t : Solve 0 h U (0+R.length) R) :
    R.flatten.length ≤ 2*h := by
  induction h generalizing U R with
  | zero =>
    by_cases empty : R = []
    · simp [empty]
    have pos : 1 ≤ R.length := by
      have ne : R.length ≠ 0 := mt List.length_eq_zero_iff.mp empty
      omega
    have bound := w.card
    have cap := (w.compress (by omega) t).1
    omega
  | succ h ih =>
    obtain ⟨b,q,le,small,no,yes⟩ := ask t
    obtain ⟨V,S,v,_,_,_,charge,s⟩ := small_move w (by omega) no yes
    have := ih v (Tree.weaken s le)
    omega

private theorem facts (cr : Criterion f j r) (w : Family U R)
    (hd : 1 ≤ d) (dr : d ≤ r) (lt : d+R.length < U.length)
    (short : h+2 ≤ U.length) (score : j+2*h ≤ U.length+R.length+3*d)
    (t : Solve d h U (d+R.length) R) :
    2*d+R.length ≤ h ∧ gamma d ≤ f d ∧ f d+4 ≤ j ∧
      3*d ≤ h-R.length+f d+1 ∧ h+3 ≤ U.length := by
  obtain ⟨cost,s⟩ := w.compress lt t
  have low := twice_bad (by omega) (by omega) s
  have line := cr hd dr (by omega) (by omega) (by omega) s
  omega

/-- Forcing one endpoint of a touched mark consumes the actual positive
    answer only. The remaining disjoint marks are compressed separately. -/
private theorem cannot_touch (w : Family U R)
    (lt : d+R.length < U.length) (short : h+1+2 ≤ U.length)
    (score : j+2*(h+1) ≤ U.length+R.length+3*d)
    (margin : gamma d+4 ≤ j) (bd : b < d)
    (yes : Tree b h (fun X => Valid U (d+R.length) R X ∧ Touch q X)) :
    ¬ Touch q R.flatten := by
  rintro ⟨a,af,aq⟩
  obtain ⟨p,hp,ap⟩ := List.mem_flatten.mp af
  obtain ⟨V,S,v,lv,ls,_,s⟩ := resolve w hp ⟨a,ap,aq⟩ yes
  obtain ⟨cost,compressed⟩ := v.compress (by omega) s
  have := previous bd (by omega) compressed
  omega

private theorem free_size (w : Family U R) (free : ¬ Touch q R.flatten)
    (low : 2*d+R.length ≤ h+1) (high : 3*d ≤ h+1-R.length+f d+1)
    (score : j+2*(h+1) ≤ U.length+R.length+3*d)
    (cmp : gamma d ≤ f d) (bd : b < d)
    (no : Tree b h (fun X => Valid U (d+R.length) R X ∧ ¬ Touch q X)) :
    j ≤ (effective U q).length+f d+1 := by
  apply Nat.le_of_not_gt
  intro bad
  have count := sizes U q
  obtain ⟨cost,compressed⟩ := (w.negative free).compress (by omega) (miss no)
  have := previous bd (by omega) compressed
  omega

private theorem large_move (w : Family U R) (lt : d+R.length < U.length)
    (short : h+1+2 ≤ U.length) (score : j+2*(h+1) ≤ U.length+R.length+3*d)
    (low : 2*d+R.length ≤ h+1) (cmp : gamma d ≤ f d) (margin : f d+4 ≤ j)
    (high : 3*d ≤ h+1-R.length+f d+1) (bd : b < d)
    (no : Tree b h (fun X => Valid U (d+R.length) R X ∧ ¬ Touch q X))
    (yes : Tree b h (fun X => Valid U (d+R.length) R X ∧ Touch q X)) :
    ∃ S, Family U S ∧ S.length = R.length+1 ∧
      R.flatten.length+j ≤ S.flatten.length+f d+1 ∧ Solve (d-1) h U (d-1+S.length) S := by
  have free := cannot_touch w lt short score (by omega) bd yes
  have len := free_size w free low high score cmp bd no
  have nd : (effective U q).Nodup := w.unique.sublist (List.filter_sublist ..)
  have sub : effective U q ⊆ U := (List.filter_sublist ..).subset
  have disjoint : ¬ Touch (effective U q) R.flatten := by
    rintro ⟨i,ir,iq⟩
    exact free ⟨i,ir,effective_sub iq⟩
  refine ⟨effective U q :: R,w.insert nd (by omega) sub disjoint,rfl,?_,?_⟩
  · rw [List.flatten_cons,List.length_append]
    omega
  · apply Tree.weaken _ (by omega : b ≤ d-1)
    apply yes.mono
    rintro X ⟨nx,sx,lx,hit⟩
    obtain ⟨i,ix,iq⟩ := hit _ List.mem_cons_self
    rw [List.length_cons] at lx
    exact ⟨⟨nx,sx,by omega,fun p hp => hit _ (.tail _ hp)⟩,i,ix,effective_sub iq⟩

/-- The invariant used in the marked-set lower bound. A large positive
    answer adds an entire mark. A small answer loses at most two units
    of marked size. The final marked size is covered by `terminal`. -/
theorem account (cr : Criterion f j r) (w : Family U R) (dr : d ≤ r)
    (room : d = 0 ∨ (d+R.length < U.length ∧ h+2 ≤ U.length ∧
      j+2*h ≤ U.length+R.length+3*d))
    (t : Solve d h U (d+R.length) R) :
    R.flatten.length + d*(j+1) ≤ 2*h + total f d := by
  induction h generalizing U R d with
  | zero =>
    rcases room with empty | ⟨lt,short,score⟩
    · subst d
      simpa [total] using terminal w t
    by_cases empty : d = 0
    · subst d
      simpa [total] using terminal w t
    have := (facts cr w (by omega) dr lt short score t).1
    omega
  | succ h ih =>
    by_cases empty : d = 0
    · subst d
      simpa [total] using terminal w t
    obtain ⟨lt,short,score⟩ := room.resolve_left empty
    obtain ⟨low,cmp,margin,high,gap⟩ := facts cr w (by omega) dr lt short score t
    obtain ⟨b,q,le,small,no,yes⟩ := ask t
    rcases small with size | bd
    · obtain ⟨V,S,v,count,items,combined,charge,s⟩ := small_move w size no yes
      have := ih v dr (.inr (by omega)) (Tree.weaken s le)
      omega
    · obtain ⟨S,v,count,charge,s⟩ :=
        large_move w lt short score low cmp margin high bd no yes
      have prev := ih v (by omega : d-1 ≤ r) (.inr (by omega)) s
      cases d with
      | zero => omega
      | succ d =>
        rw [Nat.add_sub_cancel] at prev
        rw [total, Nat.succ_mul]
        omega

end HHW.Budget.Equal
