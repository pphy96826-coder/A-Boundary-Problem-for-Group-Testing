import Budget.PairTuran
import Budget.PairCounting
import Budget.PairOdd

/-!
# Two good items and the next line past half density

With only two good items, each pair test is an equality test for
their location. More generally the Turán bound at q=1 settles the
small cases of the one-more-defective construction.
-/

namespace HHW.ExactPairs

open HHW.Lower (Touch Valid)
open Graph (Edges)

variable {n d h a b : Nat} {X Y U : List Nat} {P : List Nat → Prop}

namespace TwoGood

private def pairs : Nat → Edges
  | 0 => []
  | n+1 => pairs n ++ (List.range n).map (fun i => (i,n))

private theorem mem : (a,b) ∈ pairs n ↔ a < b ∧ b < n := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    simp only [pairs,List.mem_append,ih,List.mem_map,List.mem_range,Prod.mk.injEq]
    constructor
    · rintro (⟨_,_⟩ | ⟨i,_,_,_⟩) <;> omega
    · intro e
      by_cases eq : b = n
      · exact .inr ⟨a,by omega,rfl,eq.symm⟩
      · left
        omega

private theorem size (n : Nat) :
    2*(pairs (n+1)).length = (n+1)*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pairs,List.length_append,List.length_map,List.length_range,Nat.mul_add,ih]
    rw [Nat.succ_mul (n+1) (n+1),Nat.mul_succ (n+1) n]
    omega

private theorem missing (lt : X.length < U.length) (nd : U.Nodup) :
    ∃ i ∈ U, i ∉ X := by
  apply Classical.byContradiction
  intro no
  have sub : U ⊆ X := by
    intro i hi
    by_cases m : i ∈ X
    · exact m
    · exact False.elim (no ⟨i,hi,m⟩)
  exact Nat.not_le_of_gt lt (nd.length_le_of_subset sub)

private theorem location (hx : Valid (List.range (d+2)) d [] X) :
    ∃ a b, (a,b) ∈ pairs (d+2) ∧ ¬ Touch [a,b] X := by
  have len := hx.2.2.1
  obtain ⟨a,an,ax⟩ := missing (X := X) (U := List.range (d+2))
    (by rw [List.length_range]; omega) List.nodup_range
  obtain ⟨b,bn,bx⟩ := missing (X := a :: X) (U := List.range (d+2))
    (by rw [List.length_range,List.length_cons]; omega) List.nodup_range
  have ba : b ≠ a := fun e => bx (List.mem_cons.mpr (.inl e))
  have by' : b ∉ X := fun m => bx (.tail _ m)
  by_cases lt : a < b
  · refine ⟨a,b,mem.mpr ⟨lt,List.mem_range.mp bn⟩,?_⟩
    rw [Lower.Pair.cons_touch, Lower.Pair.cons_touch]
    simp [Touch,ax,by']
  · refine ⟨b,a,mem.mpr ⟨by omega,List.mem_range.mp an⟩,?_⟩
    rw [Lower.Pair.cons_touch, Lower.Pair.cons_touch]
    simp [Touch,ax,by']

private theorem identified (ha : a < b) (hb : b < d+2)
    (hx : Valid (List.range (d+2)) d [] X) (miss : ¬ Touch [a,b] X) :
    (a :: b :: X).Perm (List.range (d+2)) := by
  have ax : a ∉ X := fun m => miss ⟨a,m,by simp⟩
  have bx : b ∉ X := fun m => miss ⟨b,m,by simp⟩
  have nd : (a :: b :: X).Nodup := by
    simp [Nat.ne_of_lt ha,ax,bx,hx.1]
  exact Odd.perm_of_size nd List.nodup_range
    (List.cons_subset.mpr ⟨List.mem_range.mpr (by omega),
      List.cons_subset.mpr ⟨List.mem_range.mpr hb,hx.2.1⟩⟩)
    (by simp [hx.2.2.1])

private theorem scan (E : Edges) (legal : E ⊆ pairs (d+2))
    (valid : ∀ X, P X → Valid (List.range (d+2)) d [] X)
    (cover : ∀ X, P X → ∃ a b, (a,b) ∈ E ∧ ¬ Touch [a,b] X) :
    Tree (d+2) (E.length-1) P := by
  induction E generalizing P with
  | nil =>
    apply Tree.leaf
    intro X Y hx _
    obtain ⟨_,_,mem,_⟩ := cover X hx
    contradiction
  | cons e E ih =>
    obtain ⟨a,b⟩ := e
    have ab := mem.mp (legal (.head _))
    have one (X Y : List Nat) (hx : P X) (hy : P Y)
        (mx : ¬ Touch [a,b] X) (my : ¬ Touch [a,b] Y) : X.Perm Y :=
      ((identified ab.1 ab.2 (valid X hx) mx).trans
        (identified ab.1 ab.2 (valid Y hy) my).symm).cons_inv.cons_inv
    by_cases done : E = []
    · subst E
      have out : ∀ X, P X → ¬ Touch [a,b] X := by
        intro X hx
        obtain ⟨i,j,hit,no⟩ := cover X hx
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hit)
        exact no
      exact .leaf (fun X Y hx hy => one X Y hx hy (out X hx) (out Y hy))
    have pos := List.length_pos_iff.mpr done
    rw [List.length_cons,show E.length+1-1 = E.length-1+1 by omega]
    refine Tree.ask a b (by omega) ab.2 (by omega)
      (.leaf (fun X Y hx hy => one X Y hx.1 hy.1 hx.2 hy.2)) ?_
    apply ih (fun _ m => legal (.tail _ m)) (fun X hx => valid X hx.1)
    intro X hx
    obtain ⟨i,j,hit,no⟩ := cover X hx.1
    rcases List.mem_cons.mp hit with eq | rest
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact False.elim (no hx.2)
    · exact ⟨i,j,rest,no⟩

theorem upper (d : Nat) : Solvable (d+2) d ((d+2)*(d+1)/2-1) := by
  have t := scan (pairs (d+2)) (List.Subset.refl _) (P := Valid (List.range (d+2)) d [])
    (fun _ hx => hx) (fun _ => location)
  have e : 2*(pairs (d+2)).length = (d+2)*(d+1) := size (d+1)
  exact t.lift (by omega)

end TwoGood

/-- Exact height for two good items. -/
theorem two_good (d : Nat) : Exact (d+2) d ((d+2)*(d+1)/2-1) := by
  refine ⟨TwoGood.upper d, ?_⟩
  intro h ht s
  have le := turan_lower (by omega) s d
  rw [show d+2-d-1 = 1 by omega,Nat.one_mul,Nat.mul_assoc 2 d d,
    Nat.mul_succ d d] at le
  rw [Nat.mul_succ,Nat.add_mul,Nat.two_mul] at ht
  omega

/-- One more defective than good, including the three smallest
    counts for which the untruncated pair bound is insufficient. -/
theorem odd (hd : 4 ≤ d) :
    Exact (2*d-1) d (max ((2*d-1+3*d)/2-1) (2*d+2)) := by
  by_cases big : 7 ≤ d
  · rw [Nat.max_eq_left (by omega)]
    exact formula_odd big
  rw [Nat.max_eq_right (by omega)]
  refine ⟨odd_small_upper hd (by omega), ?_⟩
  intro h ht s
  have le := turan_lower (by omega) s 1
  simp only [Nat.mul_one] at le
  omega

theorem five : Exact 5 3 9 := two_good 3

#print axioms two_good
#print axioms odd
#print axioms five

end HHW.ExactPairs
