import Boundary.Engine

namespace HHW.Longer.Wide
open Lower Lower.Kernel Boundary Boundary.Speed
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/- Use the same packed query checker and arity-specialized counter as the
   earlier boundary proof. Here the size guard and binomial table run to 31. -/
/-- A short list occupies three length bits followed by five bits per item. -/
private def short (u : Nat) : List Nat :=
  (List.range (u % 8)).map fun i => (u >>> (3 + 5*i)) % 32

/-- Read one proposed lower-bound certificate entry. There is no trust
    in the encoding. Any natural number produces a candidate for the
    same universal soundness theorem, which checks all its details. -/
def decode31 (r : Nat) : Entry :=
  let n := r % 32
  let d := (r >>> 5) % 32
  let h := (r >>> 10) % 32
  let k := (r >>> 15) % 16
  let w := (r >>> 19) % 64
  let pools := (List.range k).map fun i => short (r >>> (25+28*i))
  let rules := (List.range w).map fun i =>
    let t := r >>> (25+28*k+(71+5*n)*i)
    (⟨t % 2 == 1, short (t >>> 1), (t >>> 29) % 16384,
      short (t >>> 43), (t >>> 71) % (2^(5*n))⟩ : Witness)
  ⟨⟨n, d, h, pools⟩, rules⟩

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
theorem pack_mod31 {X : List Nat} (hx : X.Nodup) (hlen : X.length ≤ 31) :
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

/-- At most 31 distinct digits occur. Equality with the original length
    therefore certifies that no label was used twice. -/
theorem nodup_of_pack_mod31 {X : List Nat} (hlen : X.length ≤ 31)
    (h : pack X % 63 = X.length) : X.Nodup := by
  obtain ⟨Y, hsub, hxy, hn⟩ := distinct_sublist X
  have eq : pack X = pack Y :=
    calc pack X = pack X &&& pack Y := (pack_subset.mpr hxy).symm
         _ = pack Y &&& pack X := Nat.and_comm _ _
         _ = pack Y := pack_subset.mpr hsub.subset
  rw [eq, pack_mod31 hn (Nat.le_trans hsub.length_le hlen)] at h
  exact hsub.eq_of_length h ▸ hn

def checkWitness31 (w : Witness) (past : List Claim)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) : Bool :=
  match past[w.back]?.bind (fun s => expand s w.cuts) with
  | none => false
  | some t =>
    let img := packRange w.mapItem t.n
    let rp := if w.positive then w.query :: R else R
    let univ := if w.positive then pack U else diff (pack U) (pack w.query)
    t.h == h && t.d == d && t.n ≤ 31 && img % 63 == t.n &&
      img &&& univ == img && checkPools w.mapItem rp t.pools

private theorem checkPools_sound {f : Nat → Nat} {R S : List (List Nat)}
    (h : checkPools f R S = true) : ∀ p ∈ R, ∃ s ∈ S, s.map f ⊆ p := by
  intro p hp
  obtain ⟨i, hi, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p hp)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hi
  rw [packMap_eq] at he
  exact ⟨s, hs, pack_subset.mp (eq_of_beq he)⟩

theorem checkWitness_sound31 {w : Witness} {past : List Claim}
    {h d : Nat} {U : List Nat} {R : List (List Nat)}
    (ok : checkWitness31 w past h U d R = true) : w.check past h U d R = true := by
  unfold checkWitness31 at ok
  unfold Witness.check
  split at ok
  · contradiction
  · rename_i t eq
    rw [eq]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, packRange_eq] at ok
    obtain ⟨⟨⟨⟨⟨ht, hd⟩, hlen⟩, hcard⟩, hsub⟩, hp⟩ := ok
    have hnd : ((List.range t.n).map w.mapItem).Nodup :=
      nodup_of_pack_mod31 (by simpa using hlen) (by simpa using hcard)
    have hpool := checkPools_sound hp
    simp only [Bool.and_eq_true, renameOK, decide_eq_true_eq]
    refine ⟨⟨ht, hd⟩, hnd, ?_, ?_⟩
    · apply pack_subset.mp
      unfold Witness.subproblem
      cases e : w.positive <;> simpa [e, pack_avoid] using hsub
    · unfold Witness.subproblem
      cases e : w.positive <;> simpa [e] using hpool

/-- The binomial coefficient at index i is stored in digit i of base 2^32. -/
def table31 (d : Nat) : Nat :=
  match d with
  | 0 => 0x00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001_00000001
  | 1 => 0x0000001F_0000001E_0000001D_0000001C_0000001B_0000001A_00000019_00000018_00000017_00000016_00000015_00000014_00000013_00000012_00000011_00000010_0000000F_0000000E_0000000D_0000000C_0000000B_0000000A_00000009_00000008_00000007_00000006_00000005_00000004_00000003_00000002_00000001_00000000
  | 2 => 0x000001D1_000001B3_00000196_0000017A_0000015F_00000145_0000012C_00000114_000000FD_000000E7_000000D2_000000BE_000000AB_00000099_00000088_00000078_00000069_0000005B_0000004E_00000042_00000037_0000002D_00000024_0000001C_00000015_0000000F_0000000A_00000006_00000003_00000001_00000000_00000000
  | 3 => 0x0000118F_00000FDC_00000E46_00000CCC_00000B6D_00000A28_000008FC_000007E8_000006EB_00000604_00000532_00000474_000003C9_00000330_000002A8_00000230_000001C7_0000016C_0000011E_000000DC_000000A5_00000078_00000054_00000038_00000023_00000014_0000000A_00000004_00000001_00000000_00000000_00000000
  | 4 => 0x00007AE9_00006B0D_00005CC7_00004FFB_0000448E_00003A66_0000316A_00002982_00002297_00001C93_00001761_000012ED_00000F24_00000BF4_0000094C_0000071C_00000555_000003E9_000002CB_000001EF_0000014A_000000D2_0000007E_00000046_00000023_0000000F_00000005_00000001_00000000_00000000_00000000_00000000
  | 5 => 0x000297B7_00022CAA_0001CFE3_00017FE8_00013B5A_000100F4_0000CF8A_0000A608_00008371_000066DE_00004F7D_00003C90_00002D6C_00002178_0000182C_00001110_00000BBB_000007D2_00000507_00000318_000001CE_000000FC_0000007E_00000038_00000015_00000006_00000001_00000000_00000000_00000000_00000000_00000000
  | 6 => 0x000B3C19_00090F6F_00073F8C_0005BFA4_0004844A_00038356_0002B3CC_00020DC4_00018A53_00012375_0000D3F8_00009768_000069FC_00004884_00003058_00001F48_0000138D_00000BBB_000006B4_0000039C_000001CE_000000D2_00000054_0000001C_00000007_00000001_00000000_00000000_00000000_00000000_00000000_00000000
  | 7 => 0x00281FC7_001F1058_0017D0CC_00121128_000D8CDE_000A0988_000755BC_000547F8_0003BDA5_00029A30_0001C638_00012ED0_0000C4D4_00007C50_00004BF8_00002CB0_00001923_00000D68_000006B4_00000318_0000014A_00000078_00000024_00000008_00000001_00000000_00000000_00000000_00000000_00000000_00000000_00000000
  | 8 => 0x00785F55_00594EFD_00417E31_002F6D09_0021E02B_0017D6A3_001080E7_000B38EF_00077B4A_0004E11A_00031AE2_0001EC12_0001273E_0000AAEE_00005EF6_00003246_00001923_00000BBB_00000507_000001EF_000000A5_0000002D_00000009_00000001_00000000_00000000_00000000_00000000_00000000_00000000_00000000_00000000
  | 9 => 0x01339E4B_00DA4F4E_0098D11D_00696414_004783E9_002FAD46_001F2C5F_0013F370_000C7826_0007970C_00047C2A_00029018_000168DA_0000BDEC_00005EF6_00002CB0_0000138D_000007D2_000002CB_000000DC_00000037_0000000A_00000001_00000000_00000000_00000000_00000000_00000000_00000000_00000000_00000000_00000000
  | 10 => 0x02A4C2A5_01CA7357_0131A23A_00C83E26_0080BA3D_00510CF7_0031E098_001DED28_00117502_0009DDF6_000561CC_0002D1B4_000168DA_0000AAEE_00004BF8_00001F48_00000BBB_000003E9_0000011E_00000042_0000000B_00000001_00000000_00000000_00000000_00000000_00000000_00000000_00000000_00000000_00000000_00000000
  | _ => 0

/-- Check all 352 digits against the general Pascal recurrence in Lower.Count. -/
private theorem table_ok :
    (List.range 11).all (fun d =>
      (List.range 32).all (fun i => choose (table31 d) i == binom i d)) = true := by
  decide +kernel

theorem choose_eq31 {d i : Nat} (hd : d ≤ 10) (hi : i ≤ 31) :
    choose (table31 d) i = binom i d :=
  eq_of_beq (List.all_eq_true.mp
    (List.all_eq_true.mp table_ok d (List.mem_range.mpr (Nat.lt_succ_of_le hd)))
    i (List.mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem tally_eq31 {U : List Nat} {d : Nat} (R : List (List Nat))
    (hu : U.Nodup) (hn : U.length ≤ 31) (hd : d ≤ 10) :
    tally (table31 d) (pack U) (R.map pack) = count U d R := by
  induction R generalizing U with
  | nil =>
    rw [List.map_nil, tally, pack_mod31 hu hn, choose_eq31 hd hn]
    rfl
  | cons p R ih =>
    have small : (avoid U p).length ≤ 31 :=
      Nat.le_trans (List.length_filter_le _ U) hn
    rw [List.map_cons, tally, ← pack_avoid, ih hu hn, ih (U := avoid U p) (List.Pairwise.filter _ hu) small]
    have split := count_split U d R p
    omega

theorem tally_avoid31 {U : List Nat} {d : Nat} (R : List (List Nat))
    (hu : U.Nodup) (hn : U.length ≤ 31) (hd : d ≤ 10) (q : List Nat) :
    tally (table31 d) (diff (pack U) (pack q)) (R.map pack) = count (avoid U q) d R := by
  rw [← pack_avoid]
  exact tally_eq31 R (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ U) hn) hd

private def acceptance (ws : List Witness) (u : Nat) (t : Nat) (ps : List Nat)
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (tally t (diff u lo) ps + half < total) ||
  decide (half < tally t (diff u hi) ps)

theorem inspect_sound31 {left right : Nat} {ws : List Witness} {u t : Nat}
    {ps : List Nat} {total half lo hi : Nat}
    (ok : inspect left right ws u t ps total half lo hi = true) :
    acceptance ws u t ps total half lo hi = true := by
  simp only [inspect, fastTally_eq] at ok
  simp only [acceptance, Bool.or_eq_true]
  split at ok
  · split at ok
    · contradiction
    · exact .inr ok
    · exact .inl (.inl (byIndex_sound ok))
  · exact .inl (.inr ok)
  · exact .inl (.inl (byIndex_sound ok))

def checkedBranches31 (left right : Nat) (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) (total : Nat) : Bool :=
  ws.all (fun w => checkWitness31 w past h U d R) &&
    Lower.Kernel.cover U R (inspect left right ws (pack U) (table31 d) (R.map pack) total (2 ^ h))

theorem checkedBranches_sound31 {left right : Nat} {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R : List (List Nat)}
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 31) (hd : d ≤ 10)
    (ok : checkedBranches31 left right past ws h U d R (count U d R) = true) :
    ¬ Solve (h+1) U d R := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, hl, hh, b⟩ := Lower.Kernel.cover_sound covered hr canon
  have blocked := inspect_sound31 b
  simp only [acceptance, Bool.or_eq_true, decide_eq_true_eq, tally_avoid31 R hu hn hd] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact Witness.sound hp (checkWitness_sound31 (List.all_eq_true.mp checked w hw))
      (blocks_sound hit) hl hh tr
  · have bound := count_le hu (tr.pos hl)
    rw [count_split U d R lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (count_le (List.Pairwise.filter _ hu) (tr.neg hh))

def checkOne31 (left right : Nat) (past : List Claim) (e : Entry) : Bool :=
  let s := e.claim
  let U := List.range s.n
  let total := fastTally (table31 s.d) (pack U) (s.pools.map pack)
  decide (s.n ≤ 31 ∧ s.d ≤ 10) &&
    (decide (2 ^ s.h < total) ||
      match s.h with
      | 0 => false
      | h+1 => checkedBranches31 left right past e.rules h U s.d s.pools total)

theorem checkOne_sound31 {left right : Nat} {e : Entry} {past : List Claim} (hp : Proven past)
    (ok : checkOne31 left right past e = true) : e.claim.Hard := by
  unfold checkOne31 at ok
  obtain ⟨small, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  have len : (List.range e.claim.n).length ≤ 31 := by simpa
  rw [fastTally_eq, tally_eq31 _ List.nodup_range len hd] at pass
  rcases Bool.or_eq_true_iff.mp pass with cap | checks
  · exact Claim.capacity (of_decide_eq_true cap)
  · unfold Claim.Hard
    cases hh : e.claim.h with
    | zero => simp [hh] at checks
    | succ h =>
      rw [hh] at checks
      exact checkedBranches_sound31 hp List.nodup_range len hd checks

theorem record31 (r left right : Nat) {past : List Claim}
    (hp : Proven past) (ok : checkOne31 left right past (decode31 r) = true) :
    (decode31 r).claim.Hard := checkOne_sound31 hp ok

end HHW.Longer.Wide
