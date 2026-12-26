import Budget.PairResult

/-!
# A final all-positive branch on twice as many items as defectives

After d disjoint positive tests on 2d items, each pair has exactly
one good endpoint. Three cross-tests suffice to determine both of
the first two orientations. Their good endpoints then supply the
padding for the remaining d-2 tests.
-/

namespace HHW.ExactPairs

open HHW.Lower (Touch)
open Sweep (Marked)

namespace Orient

variable {n d i j r a b h : Nat} {X : List Nat} {P : List Nat → Prop}

private def pick (n : Nat) (X : List Nat) (i : Nat) : Nat :=
  if i ∈ X then i else n-i-1

/-- Whenever the number of marked disjoint pairs exhausts the
    defective count, neither endpoint can share its pair with another
    defective. The argument works also with extra unpaired items. -/
theorem opposite (hn : 2*d ≤ n) (hx : Marked n d d 0 X) (hi : i < d) :
    n-i-1 ∈ X ↔ i ∉ X := by
  have nd : ((List.range d).map (pick n X)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro j k jd kd jk
    have lj := List.mem_range.mp jd
    have lk := List.mem_range.mp kd
    unfold pick
    split <;> split <;> omega
  have sub : (List.range d).map (pick n X) ⊆ X := by
    intro y hy
    obtain ⟨j,jd,rfl⟩ := List.mem_map.mp hy
    have either := hx.2 j (Nat.zero_le _) (List.mem_range.mp jd)
    unfold pick
    split <;> first | assumption | exact either.resolve_left (by assumption)
  refine ⟨?_, fun miss => (hx.2 i (Nat.zero_le _) hi).resolve_left miss⟩
  intro high low
  have out : n-i-1 ∉ (List.range d).map (pick n X) := by
    intro mem
    obtain ⟨j,jd,eq⟩ := List.mem_map.mp mem
    have lj := List.mem_range.mp jd
    unfold pick at eq
    split at eq
    · omega
    · have : j = i := by omega
      subst j
      contradiction
  have long := (List.nodup_cons.mpr ⟨out,nd⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨high,sub⟩)
  rw [List.length_cons,List.length_map,List.length_range,hx.1.2.2.1] at long
  omega

/-- Once a good label is available, ask for the remaining bits in order. -/
private theorem remaining (hd : 2 ≤ d) (g : Nat) (hg : g < 2*d)
    (out : ∀ i, 2 ≤ i → i < d → i ≠ g)
    (start : 2 ≤ j) (endAt : j+r = d)
    (mark : ∀ X, P X → Marked (2*d) d d 0 X) (pad : ∀ X, P X → g ∉ X)
    (agree : ∀ X Y, P X → P Y → ∀ i, i < j → (i ∈ X ↔ i ∈ Y)) :
    Tree (2*d) r P := by
  induction r generalizing j P with
  | zero =>
    apply Tree.leaf
    intro X Y hx hy
    apply (List.perm_ext_iff_of_nodup (mark X hx).1.1 (mark Y hy).1.1).mpr
    intro i
    by_cases low : i < d
    · exact agree X Y hx hy i (by omega)
    by_cases high : i < 2*d
    · let z := 2*d-i-1
      have zi : 2*d-z-1 = i := by unfold z; omega
      have zl : z < d := by unfold z; omega
      have ax := opposite (Nat.le_refl _) (mark X hx) zl
      have ay := opposite (Nat.le_refl _) (mark Y hy) zl
      rw [zi] at ax ay
      rw [ax,ay,agree X Y hx hy z (by omega)]
    · have miss : ∀ Z, P Z → i ∉ Z := by
        intro Z hz mem
        have := List.mem_range.mp ((mark Z hz).1.2.1 mem)
        omega
      simp [miss X hx,miss Y hy]
  | succ r ih =>
    have test : ∀ X, P X → (Touch [j,g] X ↔ j ∈ X) := by
      intro X hx
      rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch]
      simp [Touch,pad X hx]
    refine Tree.ask j g (by omega) hg (out j start (by omega)) ?_ ?_
    · refine ih (j := j+1) (by omega) (by omega)
        (fun X hx => mark X hx.1) (fun X hx => pad X hx.1) ?_
      intro X Y hx hy i lt
      by_cases small : i < j
      · exact agree X Y hx.1 hy.1 i small
      rw [show i = j by omega, ← test X hx.1, ← test Y hy.1]
      simp [hx.2,hy.2]
    · refine ih (j := j+1) (by omega) (by omega)
        (fun X hx => mark X hx.1) (fun X hx => pad X hx.1) ?_
      intro X Y hx hy i lt
      by_cases small : i < j
      · exact agree X Y hx.1 hy.1 i small
      rw [show i = j by omega, ← test X hx.1, ← test Y hy.1]
      simp [hx.2,hy.2]

private theorem finish (hd : 2 ≤ d) (ha : a = 0 ∨ a = 2*d-0-1)
    (hb : b = 1 ∨ b = 2*d-1-1) (enough : d-2 ≤ h)
    (mark : ∀ X, P X → Marked (2*d) d d 0 X)
    (ok : ∀ X, P X → a ∉ X ∧ b ∉ X) : Tree (2*d) h P := by
  refine (remaining hd a (by omega) (fun i j k => by omega)
    (j := 2) (r := d-2) (by decide) (by omega) mark (fun X hx => (ok X hx).1) ?_).lift enough
  intro X Y hx hy i lt
  have ax := (ok X hx).1
  have ay := (ok Y hy).1
  have bx := (ok X hx).2
  have by' := (ok Y hy).2
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rcases ha with rfl | rfl
    · simp [ax,ay]
    · rw [opposite (Nat.le_refl _) (mark X hx) (by omega)] at ax
      rw [opposite (Nat.le_refl _) (mark Y hy) (by omega)] at ay
      simp at ax ay
      simp [ax,ay]
  · rcases hb with rfl | rfl
    · simp [bx,by']
    · rw [opposite (Nat.le_refl _) (mark X hx) (by omega)] at bx
      rw [opposite (Nat.le_refl _) (mark Y hy) (by omega)] at by'
      simp at bx by'
      simp [bx,by']

private theorem cross (hd : 2 ≤ d) (ha : a = 0 ∨ a = 2*d-0-1)
    (hb : b = 1 ∨ b = 2*d-1-1) (enough : d-2 ≤ h)
    (mark : ∀ X, P X → Marked (2*d) d d 0 X)
    (next : Tree (2*d) h (fun X => P X ∧ (a ∈ X ∨ b ∈ X))) :
    Tree (2*d) (h+1) P := by
  refine .ask a b (by omega) (by omega) (by omega) ?_ ?_
  · apply finish hd ha hb enough (fun X hx => mark X hx.1)
    exact fun X hx => ⟨fun m => hx.2 ⟨a,m,by simp⟩,fun m => hx.2 ⟨b,m,by simp⟩⟩
  · apply next.mono
    rintro X ⟨hx,z,zx,zq⟩
    rcases List.mem_cons.mp zq with rfl | zb
    · exact ⟨hx,.inl zx⟩
    · exact ⟨hx,.inr ((List.mem_singleton.mp zb) ▸ zx)⟩

end Orient

theorem even_end {d : Nat} (hd : 2 ≤ d) :
    Tree (2*d) (d+1) (Marked (2*d) d d 0) := by
  rw [show d+1 = d-2+1+1+1 by omega]
  refine Orient.cross hd (.inl rfl) (.inl rfl) (by omega) (fun _ hx => hx) ?_
  refine Orient.cross hd (.inl rfl) (.inr rfl) (by omega) (fun _ hx => hx.1) ?_
  refine Orient.cross hd (.inr rfl) (.inl rfl) (by omega) (fun _ hx => hx.1.1) ?_
  refine Orient.finish hd (.inr rfl) (.inr rfl) (Nat.le_refl _) (fun _ hx => hx.1.1.1) ?_
  rintro X ⟨⟨⟨hx,h₁⟩,h₂⟩,h₃⟩
  have a := Orient.opposite (Nat.le_refl _) hx (by omega : 0 < d)
  have b := Orient.opposite (Nat.le_refl _) hx (by omega : 1 < d)
  have first : 0 ∈ X := h₁.elim id (fun j => h₂.resolve_right (fun y => b.mp y j))
  have last : 2*d-0-1 ∉ X := fun h => a.mp h first
  exact ⟨last,fun h => b.mp h (h₃.resolve_left last)⟩

/-- This same argument covers 2d items for d at least four. -/
theorem upper_even {d : Nat} (hd : 4 ≤ d) :
    Solvable (2*d) d ((2*d+3*d)/2-1) :=
  of_last (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    ((even_end (by omega)).lift (by omega))

theorem formula_even {d : Nat} (hd : 4 ≤ d) :
    Exact (2*d) d ((2*d+3*d)/2-1) := by
  refine ⟨upper_even hd, ?_⟩
  intro t ht s
  exact Nat.not_le_of_gt ht (lower (by omega) (by omega) s)

theorem even_small_upper {d : Nat} (hd : 2 ≤ d) (tiny : d ≤ 3) :
    Solvable (2*d) d (2*d+1) :=
  of_last (Nat.le_refl _) (Nat.le_refl _) (by omega)
    ((even_end hd).lift (by omega))

#print axioms formula_even
#print axioms even_end
#print axioms upper_even

end HHW.ExactPairs
