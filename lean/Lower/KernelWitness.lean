import Lower.Witness
import Lower.KernelPack

namespace HHW.Lower.Kernel

/-- Remove repetitions while retaining a subsequence with exactly the same members. -/
private theorem distinct_sublist (X : List Nat) :
    ∃ Y : List Nat, Y.Sublist X ∧ X ⊆ Y ∧ Y.Nodup := by
  induction X with
  | nil => exact ⟨[], .slnil, List.Subset.refl _, .nil⟩
  | cons a X ih =>
    obtain ⟨Y, hsub, hxy, hn⟩ := ih
    by_cases h : a ∈ Y
    · exact ⟨Y, .cons a hsub, List.cons_subset.mpr ⟨h, hxy⟩, hn⟩
    · exact ⟨a :: Y, .cons_cons a hsub, List.cons_subset_cons _ hxy, List.nodup_cons.mpr ⟨h, hn⟩⟩

/-- At most 27 distinct digits occur. Equality with the original length
    therefore certifies that no label was used twice. -/
theorem nodup_of_pack_mod {X : List Nat} (hlen : X.length ≤ 27)
    (h : pack X % 63 = X.length) : X.Nodup := by
  obtain ⟨Y, hsub, hxy, hn⟩ := distinct_sublist X
  have eq : pack X = pack Y :=
    calc pack X = pack X &&& pack Y := (pack_subset.mpr hxy).symm
         _ = pack Y &&& pack X := Nat.and_comm _ _
         _ = pack Y := pack_subset.mpr hsub.subset
  rw [eq, pack_mod hn (Nat.le_trans hsub.length_le hlen)] at h
  exact hsub.eq_of_length h ▸ hn
def packMap (f : Nat → Nat) : List Nat → Nat
| [] => 0
| a :: l => one (f a) ||| packMap f l

def packRange (f : Nat → Nat) : Nat → Nat
| 0 => 0
| n+1 => one (f n) ||| packRange f n

def checkPools (f : Nat → Nat) (R S : List (List Nat)) : Bool :=
  let images := S.map (packMap f)
  R.all (fun p => images.any (fun s => s &&& pack p == s))

def checkWitness (w : Witness) (past : List Claim)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) : Bool :=
  match past[w.back]?.bind (fun s => expand s w.cuts) with
  | none => false
  | some t =>
    let img := packRange w.mapItem t.n
    let rp := if w.positive then w.query :: R else R
    let univ := if w.positive then pack U else diff (pack U) (pack w.query)
    t.h == h && t.d == d && t.n ≤ 27 && img % 63 == t.n &&
      img &&& univ == img && checkPools w.mapItem rp t.pools

theorem packMap_eq (f : Nat → Nat) (X : List Nat) : packMap f X = pack (X.map f) := by
  induction X with
  | nil => rfl
  | cons a X ih => rw [packMap, List.map_cons, pack_cons, ih]

theorem packRange_eq (f : Nat → Nat) (n : Nat) :
    packRange f n = pack ((List.range n).map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packRange, ih, List.range_succ, List.map_append, pack_append,
      List.map_cons, List.map_nil, pack_cons, pack_nil, Nat.or_zero, Nat.or_comm]

private theorem checkPools_sound {f : Nat → Nat} {R S : List (List Nat)}
    (h : checkPools f R S = true) : ∀ p ∈ R, ∃ s ∈ S, s.map f ⊆ p := by
  intro p hp
  obtain ⟨i, hi, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p hp)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
  rw [packMap_eq] at he
  exact ⟨s, hs, pack_subset.mp (eq_of_beq he)⟩

theorem checkWitness_sound {w : Witness} {past : List Claim}
    {h d : Nat} {U : List Nat} {R : List (List Nat)}
    (ok : checkWitness w past h U d R = true) : w.check past h U d R = true := by
  unfold checkWitness at ok
  unfold Witness.check
  split at ok
  · contradiction
  · rename_i t eq
    rw [eq]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, packRange_eq] at ok
    obtain ⟨⟨⟨⟨⟨ht, hd⟩, hlen⟩, hcard⟩, hsub⟩, hp⟩ := ok
    have hnd : ((List.range t.n).map w.mapItem).Nodup :=
      nodup_of_pack_mod (by simpa using hlen) (by simpa using hcard)
    have hpool := checkPools_sound hp
    simp only [Bool.and_eq_true, renameOK, decide_eq_true_eq]
    refine ⟨⟨ht, hd⟩, hnd, ?_, ?_⟩
    · apply pack_subset.mp
      unfold Witness.subproblem
      cases e : w.positive <;> simpa [e, pack_avoid] using hsub
    · unfold Witness.subproblem
      cases e : w.positive <;> simpa [e] using hpool

end HHW.Lower.Kernel
