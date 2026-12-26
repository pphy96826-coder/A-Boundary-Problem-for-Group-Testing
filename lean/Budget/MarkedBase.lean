import Budget.Offset

/-!
# Marked disjoint positive pairs

A marked state consists of an active universe U and disjoint positive
pairs R. Its residual defect count d is the number in excess of the one
required per pair. The labels of inactive items never need to be reused.
-/

namespace HHW.Budget.Marked

open Lower (Touch Valid avoid)

structure Well (U : List Nat) (R : List (List Nat)) : Prop where
  unique : U.Nodup
  apart : R.flatten.Nodup
  sub : R.flatten ⊆ U
  pairs : ∀ p ∈ R, ∃ a b, p = [a,b]

variable {a b d h : Nat} {q U X p : List Nat} {R : List (List Nat)}

theorem Well.card (w : Well U R) : 2*R.length ≤ U.length := by
  have eq : ∀ S : List (List Nat), (∀ p ∈ S, ∃ a b, p = [a,b]) →
      S.flatten.length = 2*S.length := by
    intro S all
    induction S with
    | nil => rfl
    | cons p S ih =>
      obtain ⟨a,b,rfl⟩ := all _ List.mem_cons_self
      have := ih (fun p hp => all p (.tail _ hp))
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        List.length_nil]
      omega
  rw [← eq _ w.pairs]
  exact w.apart.length_le_of_subset w.sub

theorem Well.on_head (w : Well U (p :: R)) (mem : a ∈ p) : a ∈ U :=
  w.sub (List.mem_flatten.mpr ⟨p, List.mem_cons_self, mem⟩)

theorem Well.fresh (w : Well U (p :: R)) (mem : a ∈ p) : a ∉ R.flatten := by
  have nd := w.apart
  rw [List.flatten_cons, List.nodup_append] at nd
  exact fun m => nd.2.2 a mem a m rfl

theorem Well.tail (w : Well U (p :: R)) : Well U R := by
  have nd := w.apart
  rw [List.flatten_cons, List.nodup_append] at nd
  refine ⟨w.unique, nd.2.1, ?_, fun l hl => w.pairs l (.tail _ hl)⟩
  intro i hi
  apply w.sub
  rw [List.flatten_cons]
  exact List.mem_append_right _ hi

theorem Well.erase (w : Well U R) (free : a ∉ R.flatten) : Well (U.erase a) R := by
  refine ⟨w.unique.erase _, w.apart, ?_, w.pairs⟩
  intro i hi
  exact w.unique.mem_erase_iff.mpr ⟨by rintro rfl; exact free hi, w.sub hi⟩

theorem Well.front (w : Well U R) (hp : p ∈ R) : Well U (p :: R.erase p) := by
  have perm := List.perm_cons_erase hp
  exact ⟨w.unique, perm.flatten.nodup w.apart, perm.flatten.symm.subset.trans w.sub,
    fun l hl => w.pairs l (perm.symm.subset hl)⟩

theorem Well.insert (w : Well U R) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (fa : a ∉ R.flatten) (fb : b ∉ R.flatten) : Well U ([a,b] :: R) := by
  refine ⟨w.unique, ?_, ?_, ?_⟩
  · simpa [List.nodup_cons, ne, fa, fb] using w.apart
  · exact List.cons_subset.mpr ⟨ha, List.cons_subset.mpr ⟨hb, w.sub⟩⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | prev
    · exact ⟨a, b, rfl⟩
    · exact w.pairs p prev

theorem Well.avoid (w : Well U R) (free : ¬ Touch q R.flatten) :
    Well (avoid U q) R := by
  refine ⟨w.unique.sublist (List.filter_sublist ..), w.apart, ?_, w.pairs⟩
  intro i hi
  exact List.mem_filter.mpr ⟨w.sub hi, decide_eq_true (fun iq => free ⟨i, hi, iq⟩)⟩

def effective (U q : List Nat) := U.filter fun a => a ∈ q

theorem sizes (U q : List Nat) : (avoid U q).length + (effective U q).length = U.length := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    unfold avoid effective at *
    by_cases mem : a ∈ q <;> simp [mem] at ih ⊢ <;> omega

theorem Well.realize (w : Well U R) (le : d+R.length ≤ U.length) :
    ∃ X, Valid U (d+R.length) R X := by
  induction R generalizing U with
  | nil =>
    exact ⟨U.take d, w.unique.sublist (List.take_sublist ..), List.take_subset _ _,
      by simp [Nat.min_eq_left (show d ≤ U.length from le)], by simp⟩
  | cons p R ih =>
    obtain ⟨a,b,rfl⟩ := w.pairs _ List.mem_cons_self
    have ha : a ∈ U := w.on_head List.mem_cons_self
    have wa := w.tail.erase (w.fresh (a := a) List.mem_cons_self)
    rw [List.length_cons] at le
    obtain ⟨X, hx⟩ := ih wa (by rw [List.length_erase_of_mem ha]; omega)
    exact ⟨a :: X, Lower.Pair.cons_valid hx
      (fun m => w.unique.not_mem_erase (hx.2.1 m)) List.erase_subset ha List.mem_cons_self⟩

private theorem full (nd : U.Nodup) (s : Lower.Solve h U d []) : HHW.Solvable U.length d h := by
  let f (i : Nat) := U[i]?.getD 0
  have eq : (List.range U.length).map f = U := by
    apply List.ext_getElem (by simp)
    intro i hi hu
    rw [List.getElem_map, List.getElem_range]
    simp [f, List.getElem?_eq_getElem hu]
  exact Lower.toSolvable (Lower.renameSolve f (by rw [eq]; exact nd)
    (by rw [eq]; exact List.Subset.refl _) (by simp) s)

/-- Contract all marked pairs. Every contraction consumes one test.
    For the zero-height obstruction, both orientations of the first
    marked pair extend the same configuration on its complement. -/
theorem Well.compress (w : Well U R) (lt : d+R.length < U.length)
    (s : Lower.Solve h U (d+R.length) R) :
    R.length ≤ h ∧ HHW.Solvable (U.length-R.length) d (h-R.length) := by
  induction R generalizing U h with
  | nil => exact ⟨Nat.zero_le _, full w.unique s⟩
  | cons p R ih =>
    obtain ⟨a,b,rfl⟩ := w.pairs _ List.mem_cons_self
    have ha : a ∈ U := w.on_head List.mem_cons_self
    have hb : b ∈ U := w.on_head (.tail _ List.mem_cons_self)
    have ne : a ≠ b := by
      have nd := w.apart
      simp only [List.flatten_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or] at nd
      exact nd.1.1
    have fa := w.fresh (a := a) List.mem_cons_self
    have fb := w.fresh (a := b) (.tail _ List.mem_cons_self)
    have wa := w.tail.erase fa
    have hb' : b ∈ U.erase a := w.unique.mem_erase_iff.mpr ⟨Ne.symm ne, hb⟩
    let V := (U.erase a).erase b
    have wv : Well V R := wa.erase fb
    have su : V ⊆ U := List.erase_subset.trans List.erase_subset
    have av : a ∉ V := fun m => w.unique.not_mem_erase (List.erase_subset m)
    rw [List.length_cons] at lt ⊢
    cases h with
    | zero =>
      obtain ⟨X, hx⟩ := wv.realize (d := d) (by
        unfold V
        rw [List.length_erase_of_mem hb', List.length_erase_of_mem ha]
        omega)
      have ax : a ∉ X := fun m => av (hx.2.1 m)
      have bx : b ∉ X := fun m => wa.unique.not_mem_erase (hx.2.1 m)
      have same := Lower.Pair.zero_unique s
        (Lower.Pair.cons_valid hx ax su ha List.mem_cons_self)
        (Lower.Pair.cons_valid hx bx su hb (.tail _ List.mem_cons_self))
      exact False.elim (ax ((List.mem_cons.mp (same.subset List.mem_cons_self)).resolve_left ne))
    | succ h =>
      have u : Lower.Solve (h+1) (a :: b :: V) (d+R.length+1) ([a,b] :: R) :=
        Lower.weakenSolve (List.cons_subset.mpr ⟨ha, List.cons_subset.mpr ⟨hb, su⟩⟩)
          (fun p hp => ⟨p, hp, List.Subset.refl _⟩) s
      have v := Lower.pair_compress ne av
        (fun q hq m => fb (List.mem_flatten.mpr ⟨q, hq, m⟩)) u
      have t : Lower.Solve h (U.erase a) (d+R.length) R :=
        Lower.weakenSolve (List.perm_cons_erase hb').subset
          (fun p hp => ⟨p, hp, List.Subset.refl _⟩) v
      obtain ⟨cost, result⟩ := ih wa (by rw [List.length_erase_of_mem ha]; omega) t
      rw [List.length_erase_of_mem ha, Nat.sub_sub, Nat.add_comm 1] at result
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨by omega, result⟩

end HHW.Budget.Marked
