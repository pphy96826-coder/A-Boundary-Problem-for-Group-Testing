import Lower.Count

/-!
# A four-good-label obstruction to singleton elimination

On six labels there are exactly two defectives. The pool {1,3,4,5}
is known positive, so the sole excluded defective pair is {0,2}.
An optimal tree takes four tests, but no singleton can open such a tree.
-/

namespace HHW.FourGood
open Lower

def items := List.range 6
def pools : List (List Nat) := [[1,3,4,5]]
def feasible := Valid items 2 pools

private def hit (q X : List Nat) := X.any (fun x => x ∈ q)

private theorem hit_iff (q X : List Nat) : hit q X = true ↔ Touch q X := by
  simp [hit,List.any_eq_true,Touch]

private def replies (qs : List (List Nat)) (X : List Nat) :=
  qs.map (fun q => hit q X)

private theorem scan (qs : List (List Nat)) {P : List Nat → Prop}
    (ok : ∀ X Y, P X → P Y → replies qs X = replies qs Y → X.Perm Y) :
    Tree qs.length P := by
  induction qs generalizing P with
  | nil => exact .leaf (fun X Y hx hy => ok _ _ hx hy rfl)
  | cons q qs ih =>
    apply Tree.ask q
    · apply ih
      rintro X Y ⟨hx,nx⟩ ⟨hy,ny⟩ eq
      have ex : hit q X = false := Bool.eq_false_iff.mpr (mt (hit_iff q X).mp nx)
      have ey : hit q Y = false := Bool.eq_false_iff.mpr (mt (hit_iff q Y).mp ny)
      apply ok X Y hx hy
      change hit q X :: replies qs X = hit q Y :: replies qs Y
      exact congr (congrArg List.cons (ex.trans ey.symm)) eq
    · apply ih
      rintro X Y ⟨hx,nx⟩ ⟨hy,ny⟩ eq
      apply ok X Y hx hy
      change hit q X :: replies qs X = hit q Y :: replies qs Y
      exact congr (congrArg List.cons (((hit_iff _ _).mpr nx).trans ((hit_iff _ _).mpr ny).symm)) eq

private def positive : List (List Nat) := [[0],[3,5],[4,5]]
private def negative : List (List Nat) := [[1],[3],[4]]

private def code (X : List Nat) : List Bool :=
  let b := hit [0,2] X
  b :: replies (if b then positive else negative) X

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem injective :
    ∀ i ∈ items, ∀ j ∈ items, i ≠ j → hit [1,3,4,5] [i,j] = true →
    ∀ k ∈ items, ∀ l ∈ items, k ≠ l → hit [1,3,4,5] [k,l] = true →
      code [i,j] = code [k,l] → (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  decide +kernel

private theorem labels {X} (hx : feasible X) :
    ∃ i ∈ items, ∃ j ∈ items, i ≠ j ∧ hit [1,3,4,5] [i,j] = true ∧ X = [i,j] := by
  obtain ⟨nd,sub,size,ok⟩ := hx
  match X with
  | [] => simp at size
  | [_] => simp at size
  | i :: j :: L =>
    simp at size
    subst L
    exact ⟨i,sub (by simp),j,sub (by simp),by simpa using nd,
      (hit_iff ..).mpr (ok [1,3,4,5] (by simp [pools])),rfl⟩

private theorem unique {X Y} (hx : feasible X) (hy : feasible Y)
    (eq : code X = code Y) : X.Perm Y := by
  obtain ⟨i,hi,j,hj,ij,p,rfl⟩ := labels hx
  obtain ⟨k,hk,l,hl,kl,q,rfl⟩ := labels hy
  rcases injective i hi j hj ij p k hk l hl kl q eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .refl _
  · exact .swap _ _ _

theorem four : Solve 4 items 2 pools := by
  apply Tree.ask [0,2]
  · apply scan negative
    rintro X Y ⟨hx,nx⟩ ⟨hy,ny⟩ eq
    apply unique hx hy
    have ex : hit [0,2] X = false := Bool.eq_false_iff.mpr (mt (hit_iff _ _).mp nx)
    have ey : hit [0,2] Y = false := Bool.eq_false_iff.mpr (mt (hit_iff _ _).mp ny)
    simp [code,ex,ey,eq]
  · apply scan positive
    rintro X Y ⟨hx,nx⟩ ⟨hy,ny⟩ eq
    apply unique hx hy
    simp [code,(hit_iff _ _).mpr nx,(hit_iff _ _).mpr ny,eq]

theorem count_exact : count items 2 pools = 14 := by decide +kernel

theorem optimal : Solve 4 items 2 pools ∧ ∀ h < 4, ¬ Solve h items 2 pools := by
  refine ⟨four,?_⟩
  intro h small t
  have cost : count items 2 pools ≤ 2^h := count_le List.nodup_range t
  rw [count_exact] at cost
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h ≤ 3)
  omega

/-- No singleton can open a tree of height four. -/
theorem no_singleton (x : Nat) :
    ¬ Tree 3 (fun X => feasible X ∧ ¬ Touch [x] X) := by
  intro t
  have tr : Solve 3 (avoid items [x]) 2 pools := by
    apply t.mono
    rintro X ⟨nx,sx,len,ok⟩
    refine ⟨⟨nx,fun _ m => (List.mem_filter.mp (sx m)).1,len,ok⟩,?_⟩
    rintro ⟨i,m,iq⟩
    exact of_decide_eq_true (List.mem_filter.mp (sx m)).2 iq
  have cost : count (avoid items [x]) 2 pools ≤ 2^3 :=
    count_le (List.Pairwise.filter _ List.nodup_range) tr
  have lower : 9 ≤ count (avoid items [x]) 2 pools := by
    by_cases hu : x ∈ items
    · exact (by decide +kernel : ∀ i ∈ items, 9 ≤ count (avoid items [i]) 2 pools) x hu
    · have eq : avoid items [x] = items := by
        apply List.filter_eq_self.mpr
        intro i hi
        exact decide_eq_true (fun m => hu (List.mem_singleton.mp m ▸ hi))
      rw [eq,count_exact]
      decide
  omega

#print axioms optimal
#print axioms no_singleton

end HHW.FourGood
