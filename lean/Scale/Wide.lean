import Lower.KernelChecker

namespace HHW.Scale

open Lower Lower.Kernel

/-- Six bits encode each image label, including labels above 31. -/
def mapItem (w : Witness) (i : Nat) : Nat := (w.labels >>> (6*i)) % 64

private theorem or_of_disjoint {x y : Nat} (h : x &&& y = 0) :
    x ||| y = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hi : (x ||| y) / 2 = x / 2 + y / 2 := by
      rw [Nat.or_div_two]
      apply ih (x / 2) (by omega)
      rw [← Nat.and_div_two, h]
    have hlo := Nat.and_mod_two_eq_one (a := x) (b := y)
    have hhi := Nat.or_mod_two_eq_one (a := x) (b := y)
    omega

private theorem pack_cons_add {a : Nat} {X : List Nat} (ha : a ∉ X) :
    pack (a :: X) = one a + pack X := by
  rw [pack]
  apply or_of_disjoint
  rw [Nat.and_comm]
  exact Decidable.byContradiction (fun h => ha (mem_pack.mpr h))

/-- In base 64 every digit contributes its value modulo 63. -/
theorem pack_mod {X : List Nat} (hx : X.Nodup) (hlen : X.length ≤ 46) :
    pack X % 63 = X.length := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    obtain ⟨ha, hX⟩ := List.nodup_cons.mp hx
    rw [List.length_cons] at hlen
    have hm : one a % 63 = 1 := by
      rw [one, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul, Nat.pow_mod,
          show 2^6 % 63 = 1 by rfl, Nat.one_pow]
    rw [pack_cons_add ha, Nat.add_mod, hm, ih hX (by omega), List.length_cons]
    omega

private theorem distinct_sublist (X : List Nat) :
    ∃ Y : List Nat, Y.Sublist X ∧ X ⊆ Y ∧ Y.Nodup := by
  induction X with
  | nil => exact ⟨[], .slnil, List.Subset.refl _, .nil⟩
  | cons a X ih =>
    obtain ⟨Y, hsub, hxy, hn⟩ := ih
    by_cases h : a ∈ Y
    · exact ⟨Y, .cons a hsub, List.cons_subset.mpr ⟨h, hxy⟩, hn⟩
    · exact ⟨a :: Y, .cons_cons a hsub, List.cons_subset_cons _ hxy, List.nodup_cons.mpr ⟨h, hn⟩⟩

/-- At most 46 distinct digits occur. Equality with the original length
    therefore certifies that no label was used twice. -/
theorem nodup_of_pack_mod {X : List Nat} (hlen : X.length ≤ 46)
    (h : pack X % 63 = X.length) : X.Nodup := by
  obtain ⟨Y, hsub, hxy, hn⟩ := distinct_sublist X
  have eq : pack X = pack Y :=
    calc pack X = pack X &&& pack Y := (pack_subset.mpr hxy).symm
         _ = pack Y &&& pack X := Nat.and_comm _ _
         _ = pack Y := pack_subset.mpr hsub.subset
  rw [eq, pack_mod hn (Nat.le_trans hsub.length_le hlen)] at h
  exact hsub.eq_of_length h ▸ hn

/-- A proof excluding a larger budget excludes any smaller one.
    Additional levels can always be filled with redundant queries. -/
theorem liftHeight {P : List Nat → Prop} {h k : Nat}
    (hk : h ≤ k) (s : Tree h P) : Tree k P := by
  induction hk with
  | refl => exact s
  | step _ ih =>
    exact .ask [] (ih.mono (fun _ hx => hx.1)) (ih.mono (fun _ hx => hx.1))

/-- Check the expanded old claim, and then the proposed injection into the
    witness branch. Neither the encoding nor a special ordering is trusted. -/
def checkWitness (w : Witness) (past : List Claim)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) : Bool :=
  match past[w.back]?.bind (fun s => expand s w.cuts) with
  | none => false
  | some t =>
    let f := mapItem w
    let img := packRange f t.n
    let rp := if w.positive then w.query :: R else R
    let univ := if w.positive then pack U else diff (pack U) (pack w.query)
    h ≤ t.h && t.d == d && t.n ≤ 46 && img % 63 == t.n &&
      img &&& univ == img && checkPools f rp t.pools

private theorem checkPools_sound {f : Nat → Nat} {R S : List (List Nat)}
    (h : checkPools f R S = true) : ∀ p ∈ R, ∃ s ∈ S, s.map f ⊆ p := by
  intro p hp
  obtain ⟨i, hi, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p hp)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
  rw [packMap_eq] at he
  exact ⟨s, hs, pack_subset.mp (eq_of_beq he)⟩

/-- If the two branches for any query in the interval were solvable at
    height h, the embedded earlier claim would also be solvable. -/
theorem witness_sound {past : List Claim} {h : Nat} {U : List Nat} {d : Nat}
    {R : List (List Nat)} {w : Witness} {lo hi q : List Nat}
    (hp : Proven past) (ok : checkWitness w past h U d R = true)
    (blocked : w.excludes lo hi = true) (l : lo ⊆ q) (u : q ⊆ hi)
    (t : Split h U d R q) : False := by
  have branch : Solve h (w.subproblem U R).1 d (w.subproblem U R).2 := by
    unfold Witness.subproblem
    unfold Witness.excludes at blocked
    split at blocked
    · rename_i pos
      rw [if_pos pos]
      exact t.pos ((of_decide_eq_true blocked).trans l)
    · rename_i neg
      rw [if_neg neg]
      exact t.neg (u.trans (of_decide_eq_true blocked))
  unfold checkWitness at ok
  split at ok
  · contradiction
  · rename_i s eq
    obtain ⟨a, ref, hx⟩ := Option.bind_eq_some_iff.mp eq
    have hard := expand_sound (hp a (List.mem_of_getElem? ref)) hx
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, packRange_eq] at ok
    obtain ⟨⟨⟨⟨⟨ht, hd⟩, hlen⟩, hcard⟩, hsub⟩, hpools⟩ := ok
    have hnd : ((List.range s.n).map (mapItem w)).Nodup :=
      nodup_of_pack_mod (by simpa using hlen) (by simpa using hcard)
    apply hard
    rw [hd]
    apply liftHeight ht
    refine renameSolve (mapItem w) hnd ?_ ?_ branch
    · apply pack_subset.mp
      unfold Witness.subproblem
      cases e : w.positive <;> simpa [e, pack_avoid] using hsub
    · have hpool := checkPools_sound hpools
      unfold Witness.subproblem
      cases e : w.positive <;> simpa [e] using hpool

end HHW.Scale
