import Scale37.Range
import Synchronization

namespace HHW.Scale.Components
open Lower Lower.Kernel Boundary.Speed Synchronization Range

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

/-!
Use the synchronized levels d, d−2, ... throughout the capacity checker.
The adaptive-tree claim, the encoding of the rows, and all branch witnesses
remain the ordinary exact-d claims of HHW.Scale.
-/

def joint (U : List Nat) (d : Nat) (P : List (List Nat)) : Nat :=
  total U (levels d) P

private theorem joint_split (U : List Nat) (d : Nat) (P : List (List Nat)) (q : List Nat) :
    joint U d P = joint (avoid U q) d P + joint U d (q :: P) := by
  unfold joint total
  induction levels d with
  | nil => rfl
  | cons k D ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [count_split U k P q, ih]
    omega

private theorem avoid_nested {U q hi : List Nat} (inc : q ⊆ hi) :
    avoid (avoid U q) hi = avoid U hi := by
  unfold avoid
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h : x ∈ hi
  · simp [h]
  · simp [h, show x ∉ q from fun m => h (inc m)]

private theorem negative_capacity {U q hi : List Nat} {d h : Nat} {R : List (List Nat)}
    (hu : U.Nodup) (lt : d < U.length) (tr : Split h U d R q) (inc : q ⊆ hi) :
    joint (avoid U hi) d R ≤ 2^h := by
  by_cases hasNo : ∃ X, Valid U d R X ∧ ¬ Touch q X
  · have both : Both h q (Valid U d R) := by
      constructor
      · apply tr.1.mono
        rintro X ⟨hx,hq⟩
        refine ⟨hx.1,?_,hx.2.2⟩
        intro a ha
        exact List.mem_filter.mpr ⟨hx.2.1 ha, decide_eq_true (fun m => hq ⟨a,ha,m⟩)⟩
      · apply tr.2.mono
        rintro X ⟨hx,hq⟩
        refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | m
        · exact hq
        · exact hx.2.2.2 _ m
    have bound : joint (avoid U q) d R ≤ 2^h := (parity_first_counts hu lt hasNo both).1
    have split := joint_split (avoid U q) d R hi
    rw [avoid_nested inc] at split
    omega
  · have fallback : Solve h U d R := by
      apply tr.2.mono
      intro X hx
      refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | m
      · exact Classical.byContradiction (fun miss => hasNo ⟨X,hx,miss⟩)
      · exact hx.2.2.2 _ m
    have bound : joint U d R ≤ 2^h := parity_count_le hu lt fallback
    have split := joint_split U d R hi
    omega

/-- Packed binomial sums at disjoint levels. The maximum of the stored
    columns is checked against the 47-bit data limit below. -/
def table (d : Nat) : Nat :=
  match d with
  | 0 => 0x000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001
  | 1 => 0x00000000002E_00000000002D_00000000002C_00000000002B_00000000002A_000000000029_000000000028_000000000027_000000000026_000000000025_000000000024_000000000023_000000000022_000000000021_000000000020_00000000001F_00000000001E_00000000001D_00000000001C_00000000001B_00000000001A_000000000019_000000000018_000000000017_000000000016_000000000015_000000000014_000000000013_000000000012_000000000011_000000000010_00000000000F_00000000000E_00000000000D_00000000000C_00000000000B_00000000000A_000000000009_000000000008_000000000007_000000000006_000000000005_000000000004_000000000003_000000000002_000000000001_000000000000
  | 2 => 0x00000000040C_0000000003DF_0000000003B3_000000000388_00000000035E_000000000335_00000000030D_0000000002E6_0000000002C0_00000000029B_000000000277_000000000254_000000000232_000000000211_0000000001F1_0000000001D2_0000000001B4_000000000197_00000000017B_000000000160_000000000146_00000000012D_000000000115_0000000000FE_0000000000E8_0000000000D3_0000000000BF_0000000000AC_00000000009A_000000000089_000000000079_00000000006A_00000000005C_00000000004F_000000000043_000000000038_00000000002E_000000000025_00000000001D_000000000016_000000000010_00000000000B_000000000007_000000000004_000000000002_000000000001_000000000001
  | 3 => 0x000000003B7A_00000000379B_0000000033E8_000000003060_000000002D02_0000000029CD_0000000026C0_0000000023DA_00000000211A_000000001E7F_000000001C08_0000000019B4_000000001782_000000001571_000000001380_0000000011AE_000000000FFA_000000000E63_000000000CE8_000000000B88_000000000A42_000000000915_000000000800_000000000702_00000000061A_000000000547_000000000488_0000000003DC_000000000342_0000000002B9_000000000240_0000000001D6_00000000017A_00000000012B_0000000000E8_0000000000B0_000000000082_00000000005D_000000000040_00000000002A_00000000001A_00000000000F_000000000008_000000000004_000000000002_000000000001_000000000000
  | 4 => 0x00000002817D_0000000249E2_0000000215FA_00000001E59A_00000001B898_000000018ECB_00000001680B_000000014431_000000012317_000000010498_00000000E890_00000000CEDC_00000000B75A_00000000A1E9_000000008E69_000000007CBB_000000006CC1_000000005E5E_000000005176_0000000045EE_000000003BAC_000000003297_000000002A97_000000002395_000000001D7B_000000001834_0000000013AC_000000000FD0_000000000C8E_0000000009D5_000000000795_0000000005BF_000000000445_00000000031A_000000000232_000000000182_000000000100_0000000000A3_000000000063_000000000039_00000000001F_000000000010_000000000008_000000000004_000000000002_000000000001_000000000001
  | 5 => 0x0000001525FC_00000012DC1A_00000010C620_0000000EE086_0000000D27EE_0000000B9923_0000000A3118_00000008ECE7_00000007C9D0_00000006C538_00000005DCA8_000000050DCC_000000045672_00000003B489_000000032620_00000002A965_000000023CA4_00000001DE46_000000018CD0_0000000146E2_000000010B36_00000000D89F_00000000AE08_000000008A73_000000006CF8_0000000054C4_000000004118_000000003148_0000000024BA_000000001AE5_000000001350_000000000D91_00000000094C_000000000632_000000000400_00000000027E_00000000017E_0000000000DB_000000000078_00000000003F_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000000
  | 6 => 0x000000916EA0_0000007E9286_0000006DCC66_0000005EEBE0_00000051C3F2_000000462ACF_0000003BF9B7_000000330CD0_0000002B4300_000000247DC8_0000001EA120_000000199354_000000153CE2_000000118859_0000000E6239_0000000BB8D4_000000097C30_000000079DEA_00000006111A_00000004CA38_00000003BF02_00000002E663_00000002385B_00000001ADE8_0000000140F0_00000000EC2C_00000000AB14_0000000079CC_000000005512_000000003A2D_0000000026DD_00000000194C_000000001000_0000000009CE_0000000005CE_000000000350_0000000001D2_0000000000F7_00000000007F_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000001
  | 7 => 0x00000345DEC4_000002C74C3E_000002597FD8_000001FA93F8_000001A8D006_00000162A537_00000126AB80_000000F39EB0_000000C85BB0_000000A3DDE8_000000853CC8_0000006BA974_000000566C92_00000044E439_000000368200_0000002AC92C_000000214CFC_00000019AF12_000000139DF8_0000000ED3C0_0000000B14BE_000000082E5B_00000005F600_000000044818_000000030728_000000021AFC_000000016FE8_00000000F61C_00000000A10A_0000000066DD_000000004000_0000000026B4_0000000016B4_000000000CE6_000000000718_0000000003C8_0000000001F6_0000000000FF_000000000080_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000000
  | 8 => 0x0000101EF36F_00000D57A731_00000AFE2759_000009039361_0000075AC35B_000005F81E24_000004D172A4_000003DDD3F4_000003157844_000002719A5C_000001EC5D94_00000180B420_0000012A478E_000000E56355_000000AEE155_000000841829_00000062CB2D_000000491C1B_000000357E23_00000026AA63_0000001B95A5_00000013674A_0000000D714A_000000092932_00000006220A_00000004070E_000000029726_00000001A10A_000000010000_000000009923_000000005923_00000000326F_000000001BBB_000000000ED5_0000000007BD_0000000003F5_0000000001FF_000000000100_000000000080_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000001
  | 9 => 0x000044F0BA2E_0000379912FD_00002C9AEBA4_000023975843_00001C3C94E8_0000164476C4_000011730420_00000D95302C_00000A7FB7E8_0000080E1D8C_00000621BFF8_000004A10BD8_00000376C44A_0000029160F5_000001E27FA0_0000015E6777_000000FB9C4A_000000B2802F_0000007D020C_0000005657A9_0000003AC204_000000275ABA_00000019E970_00000010C03E_0000000A9E34_000000069726_000000040000_000000025EF6_000000015EF6_00000000C5D3_000000006CB0_000000003A41_000000001E86_000000000FB1_0000000007F4_0000000003FF_000000000200_000000000100_000000000080_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000000
  | 10 => 0x000103171F44_0000CB7E0C47_00009EE320A3_00007B4BC860_00005F0F3378_000048CABCB4_00003757B894_000029C28868_00001F42D080_00001734B2F4_00001112F2FC_00000C71E724_000008FB22DA_00000669C1E5_000004874245_00000328DACE_0000022D3E84_0000017ABE55_000000FDBC49_000000A764A0_0000006CA29C_0000004547E2_0000002B5E72_0000001A9E34_000000100000_0000000968DA_0000000568DA_0000000309E4_00000001AAEE_00000000E51B_00000000786B_000000003E2A_000000001FA4_000000000FF3_0000000007FF_000000000400_000000000200_000000000100_000000000080_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000001
  | 11 => 0x0003601CEC8A_0002949EE043_0001F5BBBFA0_00017A6FF740_00011B60C3C8_0000D2960714_00009B3E4E80_0000717BC618_00005238F598_00003B0442A4_000029F14FA8_00001D7F6884_0000148445AA_00000E1A83C5_000009934180_0000066A66B2_0000043D282E_000002C269D9_000001C4AD90_0000011D48F0_000000B0A654_0000006B5E72_000000400000_0000002561CC_0000001561CC_0000000BF8F2_000000069018_000000038634_00000001DB46_00000000F62B_000000007DC0_000000003F96_000000001FF2_000000000FFF_000000000800_000000000400_000000000200_000000000100_000000000080_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000000
  | 12 => 0x000A1258077B_00077DB92738_000587FD6798_00040D8D7058_0002F22CAC90_00021F96A57C_0001845856FC_000112DC90E4_0000C0A39B4C_0000859F58A8_00005BAE0900_00003E2EA07C_000029AA5AD2_00001B8FD70D_000011FC958D_00000B922EDB_0000075506AD_000004929CD4_000002CDEF44_000001B0A654_000001000000_00000094A18E_00000054A18E_0000002F3FC2_00000019DDF6_0000000DE504_0000000754EC_00000003CEB8_00000001F372_00000000FD47_000000007F87_000000003FF1_000000001FFF_000000001000_000000000800_000000000400_000000000200_000000000100_000000000080_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000001
  | 13 => 0x001B11DA5F90_001394213858_000E0C23D0C0_0009FE966068_00070C69B3D8_0004ECD30E5C_0003687AB760_0002559E267C_000194FA8B30_00010F5B3288_0000B3AD2988_0000757E890C_00004BD42E3A_00003044572D_00001E47C1A0_000012B592C5_00000B608C18_000006CDEF44_000004000000_0000024F59AC_0000014F59AC_000000BAB81E_000000661690_00000036D6CE_0000001CF8D8_0000000F13D4_00000007BEE8_00000003F030_00000001FCBE_00000000FF77_000000007FF0_000000003FFF_000000002000_000000001000_000000000800_000000000400_000000000200_000000000100_000000000080_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000000
  | 14 => 0x0041EC28DFC0_002E5807A768_00204BE3D6A8_00164D4D7640_000F40E3C268_000A5410B40C_0006EB95FCAC_000495F7D630_000300FD4B00_0001F1A21878_00013DF4EEF0_0000C87665E4_00007CA237AA_00004C5DE07D_00002E161EDD_00001B608C18_000010000000_0000093210BC_0000053210BC_000002E2B710_000001935D64_000000D8A546_000000728EB6_0000003BB7E8_0000001EBF10_0000000FAB3C_00000007EC54_00000003FC24_00000001FF66_00000000FFEF_000000007FFF_000000004000_000000002000_000000001000_000000000800_000000000400_000000000200_000000000100_000000000080_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000001
  | 15 => 0x009237DC2CF0_0063DFD48588_004393F0AEE0_002D46A338A0_001E05BF7638_0013B1AEC22C_000CC618C580_00083020EF50_00052F23A450_00033D818BD8_0001FF8C9CE8_000137163704_0000BA73FF5A_00006E161EDD_000040000000_0000249F73E8_0000149F73E8_00000B6D632C_0000063B5270_000003589B60_000001C53DFC_000000EC98B6_0000007A0A00_0000003E5218_0000001F9308_0000000FE7CC_00000007FB78_00000003FF54_00000001FFEE_00000000FFFF_000000008000_000000004000_000000002000_000000001000_000000000800_000000000400_000000000200_000000000100_000000000080_000000000040_000000000020_000000000010_000000000008_000000000004_000000000002_000000000001_000000000000
  | _ => 0

private theorem slots :
    (List.range 16).all (fun d => (List.range 47).all (fun n =>
      slot (table d) n == ((levels d).map (fun k => slot (table46 k) n)).sum)) = true := by
  decide +kernel

private theorem slots_eq {d n : Nat} (hd : d ≤ 15) (hn : n ≤ 46) :
    slot (table d) n = ((levels d).map (binom n)).sum := by
  rw [eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp slots d
      (List.mem_range.mpr (Nat.lt_succ_of_le hd))) n
      (List.mem_range.mpr (Nat.lt_succ_of_le hn)))]
  congr 1
  apply List.map_congr_left
  intro k hk
  exact slot_eq46 (Nat.le_trans (mem_levels.mp hk).1 hd) hn

private theorem card {X : List Nat} (hx : X.Nodup) (hlen : X.length ≤ 46) :
    pack X % 63 = X.length :=
  Scale.pack_mod hx (by omega)


private theorem table_lt :
    (List.range 16).all (fun d =>
      (List.range 47).all (fun i => decide (slot (table d) i < 2^47))) = true := by
  decide +kernel

/- Aggregate whole disjoint components. Within one component pools may
   overlap arbitrarily. The recurrence is inclusion-exclusion, updating
   all universe sizes in one guarded subtraction per internal node. -/

abbrev Block := List (List Nat)

def stage (t : Nat) : Nat → List Nat → Nat
  | _, [] => t
  | u, p :: P =>
    packedDiff (stage t u P)
      ((stage t (diff u p) P) <<< (48 * (u % 63 - diff u p % 63)))

def build (d u : Nat) : List (List Nat) → Nat
  | [] => table d
  | g :: gs => stage (build d u gs) u g

def ValidBlocks : List Block → Prop
  | [] => True
  | g :: gs => ValidBlocks gs ∧ ∀ p ∈ g, ∀ q ∈ gs.flatten, ∀ a ∈ q, a ∉ p

def checkBlocks : List Block → Bool
  | [] => true
  | g :: gs => checkBlocks gs && decide (∀ p ∈ g, ∀ q ∈ gs.flatten, ∀ a ∈ q, a ∉ p)

theorem blocks_valid {G : List Block} (h : checkBlocks G = true) : ValidBlocks G := by
  induction G with
  | nil => exact True.intro
  | cons g G ih =>
    obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ih r,of_decide_eq_true s⟩

def detached (R : Block) (G : List Block) : Prop :=
  ValidBlocks G ∧ ∀ p ∈ R, ∀ q ∈ G.flatten, ∀ a ∈ q, a ∉ p

def sizes : List Nat → Block → List Block
  | [], P => P.map (fun p => [p])
  | m :: ms, P => P.take m :: sizes ms (P.drop m)

private theorem collapse (ms : List Nat) (P : Block) : (sizes ms P).flatten = P := by
  induction ms generalizing P with
  | nil =>
    simp only [sizes]
    induction P with
    | nil => rfl
    | cons p P ih => simp only [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  | cons m ms ih => rw [sizes, List.flatten_cons, ih, List.take_append_drop]

private theorem stage_lt {i t : Nat} (hi : i ≤ 46) (ht : slot t i < 2^47) (u : Nat) (P : List Nat) :
    slot (stage t u P) i < 2^47 := by
  cases P with
  | nil => exact ht
  | cons p P => exact choose_packedDiff_lt hi

theorem build_lt {d i : Nat} (hd : d ≤ 15) (hi : i ≤ 46) (u : Nat) (G : List (List Nat)) :
    slot (build d u G) i < 2^47 := by
  induction G with
  | nil =>
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp table_lt d (List.mem_range.mpr (Nat.lt_succ_of_le hd)))
      i (List.mem_range.mpr (Nat.lt_succ_of_le hi)))
  | cons g gs ih => exact stage_lt hi ih u g

private theorem surviving {U : List Nat} (p : List Nat) (hu : U.Nodup) (hn : U.length ≤ 46) :
    pack U % 63 - diff (pack U) (pack p) % 63 = (U.filter fun x => x ∈ p).length := by
  have len := (List.filter_append_perm (fun x => decide (x ∈ p)) U).length_eq
  rw [List.length_append] at len
  have eq : (fun x => !decide (x ∈ p)) = (fun x => decide (x ∉ p)) := by
    funext x; by_cases h : x ∈ p <;> simp [h]
  rw [eq] at len
  rw [← pack_avoid, card hu hn, card (X := avoid U p) (List.Pairwise.filter _ hu)
    (Nat.le_trans (List.length_filter_le _ U) hn)]
  unfold avoid
  omega

private theorem commute (U p q : List Nat) : avoid (avoid U p) q = avoid (avoid U q) p := by
  simp only [avoid, List.filter_filter]
  apply List.filter_congr
  intro x _
  exact Bool.and_comm _ _

theorem stage_same {U p : List Nat} {A : Block}
    (hu : U.Nodup) (hn : U.length ≤ 46)
    (sep : ∀ q ∈ A, ∀ a ∈ q, a ∉ p) (t : Nat) :
    stage t (pack (avoid U p)) (A.map pack) = stage t (pack U) (A.map pack) := by
  induction A generalizing U with
  | nil => rfl
  | cons q A ih =>
    have rest : ∀ q ∈ A, ∀ a ∈ q, a ∉ p := fun v hv => sep v (List.mem_cons_of_mem _ hv)
    have kept : ((avoid U p).filter fun x => x ∈ q) = (U.filter fun x => x ∈ q) := by
      unfold avoid
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h : x ∈ q
      · simp [h, sep q List.mem_cons_self x h]
      · simp [h]
    have eq := ih (U := avoid U q) (List.Pairwise.filter _ hu)
      (Nat.le_trans (List.length_filter_le _ U) hn) rest
    rw [List.map_cons, stage, stage,
      surviving (U := avoid U p) q (List.Pairwise.filter _ hu)
        (Nat.le_trans (List.length_filter_le _ U) hn), surviving q hu hn, kept,
      ← pack_avoid, ← pack_avoid, commute U p q, eq, ih hu hn rest]

theorem build_same {U p : List Nat} {G : List Block}
    (hu : U.Nodup) (hn : U.length ≤ 46)
    (sep : ∀ q ∈ G.flatten, ∀ a ∈ q, a ∉ p) (d : Nat) :
    build d (pack (avoid U p)) (G.map (List.map pack)) = build d (pack U) (G.map (List.map pack)) := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [List.flatten_cons] at sep
    have sl : ∀ q ∈ g, ∀ a ∈ q, a ∉ p :=
      fun q h => sep q (List.mem_append.mpr (.inl h))
    have sr : ∀ q ∈ G.flatten, ∀ a ∈ q, a ∉ p :=
      fun q h => sep q (List.mem_append.mpr (.inr h))
    rw [List.map_cons, build, build, ih sr, stage_same hu hn sl]

private theorem local_diff {i k t s : Nat} (hi : i ≤ 46) (hk : k ≤ i)
    (lt : slot t i < 2^47) (lo : slot s (i-k) ≤ slot t i) :
    slot (packedDiff t (s <<< (48*k))) i = slot t i - slot s (i-k) := by
  rw [choose_packedDiff hi _ lt, choose_shift hk]
  rwa [choose_shift hk]

theorem stage_count {U : List Nat} {d : Nat} {A : Block} {G : List Block}
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15)
    (sep : ∀ p ∈ A, ∀ q ∈ G.flatten, ∀ a ∈ q, a ∉ p)
    (done : ∀ V : List Nat, V.Nodup → V.length ≤ 46 →
       slot (build d (pack V) (G.map (List.map pack))) (pack V % 63) = joint V d G.flatten) :
    slot (stage (build d (pack U) (G.map (List.map pack))) (pack U) (A.map pack)) (pack U % 63) =
      joint U d (A ++ G.flatten) := by
  induction A generalizing U with
  | nil => exact done U hu hn
  | cons p A ih =>
    have rest : ∀ p ∈ A, ∀ q ∈ G.flatten, ∀ a ∈ q, a ∉ p :=
      fun z hz => sep z (List.mem_cons_of_mem _ hz)
    have h1 : (avoid U p).Nodup := List.Pairwise.filter _ hu
    have h2 : (avoid U p).length ≤ 46 := Nat.le_trans (List.length_filter_le _ U) hn
    have lim : pack U % 63 ≤ 46 := by rwa [card hu hn]
    have hle : diff (pack U) (pack p) % 63 ≤ pack U % 63 := by
      rw [← pack_avoid, card hu hn, card h1 h2]
      exact List.length_filter_le _ U
    have neg := ih h1 h2 rest
    rw [build_same hu hn (sep p List.mem_cons_self)] at neg
    have pos := ih hu hn rest
    have split := joint_split U d (A ++ G.flatten) p
    rw [List.map_cons, stage, List.cons_append,
      local_diff lim (Nat.sub_le _ _) (stage_lt lim (build_lt hd lim _ _) _ _) _]
    · rw [Nat.sub_sub_self hle, ← pack_avoid, neg, pos]
      omega
    · rw [Nat.sub_sub_self hle, ← pack_avoid, neg, pos]
      omega

theorem build_count {U : List Nat} {d : Nat} {G : List Block}
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) (good : ValidBlocks G) :
    slot (build d (pack U) (G.map (List.map pack))) (pack U % 63) = joint U d G.flatten := by
  induction G generalizing U with
  | nil =>
    rw [List.map_nil, build, card hu hn, slots_eq hd hn]
    rfl
  | cons g G ih =>
    obtain ⟨r,s⟩ := good
    rw [List.map_cons, build, List.flatten_cons]
    exact stage_count hu hn hd s (fun _ hv hl => ih hv hl r)

def quick (d u : Nat) (R : List Nat) (G : List (List Nat)) :=
  accelerated (build d u G) u R

theorem quick_eq {U : List Nat} {d : Nat} {R : Block} {G : List Block}
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) (ok : detached R G) :
    quick d (pack U) (R.map pack) (G.map (List.map pack)) = joint U d (R ++ G.flatten) := by
  rw [quick, accelerated_eq]
  induction R generalizing U with
  | nil => exact build_count hu hn hd ok.1
  | cons p R ih =>
    have ok' : detached R G := ⟨ok.1, fun q hq => ok.2 q (List.mem_cons_of_mem _ hq)⟩
    have x := ih (List.Pairwise.filter (fun a => decide (a ∉ p)) hu)
      (Nat.le_trans (List.length_filter_le _ U) hn) ok'
    change rangeTally (build d (pack (avoid U p)) (G.map (List.map pack))) (pack (avoid U p)) _ = _ at x
    rw [build_same hu hn (ok.2 p List.mem_cons_self)] at x
    rw [List.cons_append, List.map_cons, rangeTally, ← pack_avoid, ih hu hn ok', x]
    have split := joint_split U d (R ++ G.flatten) p
    unfold avoid at split
    omega

theorem quick_avoid {U : List Nat} {d : Nat} {R : Block} {G : List Block}
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) (ok : detached R G) (q : List Nat) :
    quick d (diff (pack U) (pack q)) (R.map pack) (G.map (List.map pack)) =
      joint (avoid U q) d (R ++ G.flatten) := by
  rw [← pack_avoid]
  exact quick_eq (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ U) hn) hd ok


/-- Omitting a label from a canonical query rules out all later labels with
    the same pool memberships. This mask is independent of the query interval. -/
private def classMask (u a : Nat) : List (List Nat) → Nat
  | [] => diff u (one a - 1)
  | p :: ps =>
    let m := classMask u a ps
    if pack p &&& one a == 0 then diff m (pack p) else m &&& pack p

private theorem pack_clear (hi : List Nat) (m : Nat) :
    pack (hi.filter (fun b => !(m.testBit (6*b)))) = diff (pack hi) m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, bit_diff, bit_pack_iff, bit_pack_iff]
  constructor
  · rintro ⟨a, h, rfl⟩
    obtain ⟨ha, hn⟩ := List.mem_filter.mp h
    exact ⟨⟨a, ha, rfl⟩, by simpa using hn⟩
  · rintro ⟨⟨a, ha, rfl⟩, hn⟩
    exact ⟨a, List.mem_filter.mpr ⟨ha, by simpa using hn⟩, rfl⟩

private theorem classMask_prop {u a b : Nat} {R : List (List Nat)}
    (h : (classMask u a R).testBit (6*b) = true) :
    a ≤ b ∧ ∀ p ∈ R, a ∈ p ↔ b ∈ p := by
  induction R with
  | nil =>
    simp only [classMask, bit_diff, one, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h
    exact ⟨by omega, by simp⟩
  | cons p ps ih =>
    rw [classMask] at h
    split at h <;> rename_i test
    · rw [bit_diff, bit_pack] at h
      obtain ⟨le, agree⟩ := ih h.1
      have ha : a ∉ p := fun ha => mem_pack.mp ha (eq_of_beq test)
      exact ⟨le, List.forall_mem_cons.mpr ⟨by simp [ha, h.2], agree⟩⟩
    · rw [Nat.testBit_and, Bool.and_eq_true, bit_pack] at h
      obtain ⟨le, agree⟩ := ih h.1
      have ha : a ∈ p := mem_pack.mpr (fun he => test (by simp [he]))
      exact ⟨le, List.forall_mem_cons.mpr ⟨by simp [ha, h.2], agree⟩⟩

private theorem clear_subset {U q hi : List Nat} {R : List (List Nat)}
    {a u : Nat} (sub : q ⊆ U) (hq : Canon U R q) (ha : a ∈ U)
    (out : a ∉ q) (upper : q ⊆ hi) :
    q ⊆ hi.filter (fun b => !((classMask u a R).testBit (6*b))) := by
  intro b hb
  apply List.mem_filter.mpr
  refine ⟨upper hb, ?_⟩
  rw [Bool.not_eq_true', ← Bool.not_eq_true]
  intro h
  obtain ⟨le, same⟩ := classMask_prop h
  have ne : a ≠ b := fun eq => out (eq.symm ▸ hb)
  exact out (hq a ha b (sub hb) (Nat.lt_of_le_of_ne le ne) same hb)

/- A ten-bit word at the front of a script selects a capacity test, a
   witness, or a split. A split also suggests where its right subtree
   begins. The proof only needs the results for both child intervals. -/
private def aux (u : Nat) (R : List (List Nat)) (act : Nat → Nat → Nat → Bool) :
    List Nat → Nat → Nat → Nat → Bool
  | [], lo, hi, z => act (Nat.mod z 1024) lo hi
  | a :: rest, lo, hi, z =>
    if hi &&& one a == 0 then aux u R act rest lo hi z
    else if Nat.mod z 1024 < 512 then act (Nat.mod z 1024) lo hi
    else
      aux u R act rest (one a ||| lo) hi (Nat.shiftRight z 10) &&
      aux u R act rest lo (diff hi (classMask u a R))
        (Nat.shiftRight z (Nat.mul 20 (Nat.sub (Nat.mod z 1024) 511)))

def visit (U : List Nat) (R : List (List Nat)) (act : Nat → Nat → Nat → Bool) (z : Nat) : Bool :=
  aux (pack U) R act U 0 (pack U) z

private theorem aux_sound {U q : List Nat} {R : List (List Nat)}
    {u z : Nat} {act : Nat → Nat → Nat → Bool} (sub : q ⊆ U) (hq : Canon U R q)
    {todo lo hi : List Nat} (rem : todo ⊆ U) (lower : lo ⊆ q) (upper : q ⊆ hi)
    (c : aux u R act todo (pack lo) (pack hi) z = true) :
    ∃ l v j, l ⊆ q ∧ q ⊆ v ∧ act j (pack l) (pack v) = true := by
  induction todo generalizing lo hi z with
  | nil => exact ⟨lo,hi,_,lower,upper,c⟩
  | cons a rest ih =>
    have rem' : rest ⊆ U := fun _ hx => rem (List.mem_cons_of_mem a hx)
    rw [aux] at c
    split at c
    · exact ih rem' lower upper c
    · split at c
      · exact ⟨lo,hi,_,lower,upper,c⟩
      · obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp c
        by_cases ha : a ∈ q
        · rw [← pack_cons] at yes
          exact ih rem' (List.cons_subset.mpr ⟨ha,lower⟩) upper yes
        · have inU : a ∈ U := rem (List.mem_cons_self ..)
          rw [← pack_clear] at no
          exact ih rem' lower (clear_subset sub hq inU ha upper) no

theorem visit_sound {U : List Nat} {R : List (List Nat)} {act : Nat → Nat → Nat → Bool} {z : Nat}
    (c : visit U R act z = true) {q : List Nat} (sub : q ⊆ U) (hq : Canon U R q) :
    ∃ lo hi j, lo ⊆ q ∧ q ⊆ hi ∧ act j (pack lo) (pack hi) = true :=
  aux_sound (u := pack U) sub hq (List.Subset.refl U) (List.nil_subset _) sub c

def look (ws : List Witness) (u d : Nat) (r : List Nat) (p : List (List Nat)) (total half : Nat) :
    Nat → Nat → Nat → Bool
  | 0, lo, _ => decide (quick d (diff u lo) r p + half < total)
  | 1, _, hi => decide (half < quick d (diff u hi) r p)
  | i+2, lo, hi => byIndex ws i lo hi

private def acceptance (ws : List Witness) (u d : Nat) (r : List Nat) (p : List (List Nat))
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (quick d (diff u lo) r p + half < total) ||
  decide (half < quick d (diff u hi) r p)

theorem look_sound {j : Nat} {ws : List Witness} {u d : Nat}
    {r : List Nat} {p : List (List Nat)} {total half lo hi : Nat}
    (ok : look ws u d r p total half j lo hi = true) :
    acceptance ws u d r p total half lo hi = true := by
  simp only [acceptance, Bool.or_eq_true]
  cases j with
  | zero => exact .inl (.inr ok)
  | succ j =>
    cases j with
    | zero => exact .inr ok
    | succ i => exact .inl (.inl (byIndex_sound ok))


def dynamicBranches (script : Nat) (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R : Block) (P : List Block) (total : Nat) : Bool :=
  ws.all (fun w => Scale.checkWitness w past h U d (R ++ P.flatten)) &&
    visit U (R ++ P.flatten) (look ws (pack U) d (R.map pack) (P.map (List.map pack)) total (2 ^ h)) script

theorem dynamicBranches_sound {script : Nat} {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R : Block} {P : List Block}
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15)
    (lt : d < U.length) (hs : detached R P)
    (ok : dynamicBranches script past ws h U d R P (joint U d (R ++ P.flatten)) = true) :
    ¬ Solve (h+1) U d (R ++ P.flatten) := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, _, hl, hh, b⟩ := visit_sound covered hr canon
  have blocked := look_sound b
  simp only [acceptance, Bool.or_eq_true, decide_eq_true_eq, quick_avoid hu hn hd hs] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact witness_sound hp (List.all_eq_true.mp checked w hw)
      (blocks_sound hit) hl hh tr
  · have bound := parity_count_le hu lt (tr.pos hl)
    rw [joint_split U d (R ++ P.flatten) lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (negative_capacity hu lt tr hh)

def test (script : Nat) (past : List Claim) (ws : List Witness)
    (n d h : Nat) (R : Block) (P : List Block) : Bool :=
  let U := List.range n
  let total := quick d (pack U) (R.map pack) (P.map (List.map pack))
  decide (n ≤ 46 ∧ d ≤ 15 ∧ d < n) &&
    (checkBlocks P && decide (∀ p ∈ R, ∀ q ∈ P.flatten, ∀ a ∈ q, a ∉ p)) &&
    (decide (2 ^ h < total) ||
      match h with
      | 0 => false
      | h+1 => dynamicBranches script past ws h U d R P total)

theorem test_sound {script : Nat} {past : List Claim} {ws : List Witness}
    {n d h : Nat} {R : Block} {P : List Block} (hp : Proven past)
    (ok : test script past ws n d h R P = true) :
    ¬ Solve h (List.range n) d (R ++ P.flatten) := by
  unfold test at ok
  obtain ⟨params, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small, packOk⟩ := Bool.and_eq_true_iff.mp params
  obtain ⟨hn, hd, lt⟩ := of_decide_eq_true small
  obtain ⟨g, split⟩ := Bool.and_eq_true_iff.mp packOk
  have disj := of_decide_eq_true split
  have hs : detached R P := ⟨blocks_valid g, disj⟩
  have len : (List.range n).length ≤ 46 := by simpa
  rw [quick_eq List.nodup_range len hd hs] at pass
  rcases Bool.or_eq_true_iff.mp pass with cap | checks
  · exact fun t => Nat.not_le_of_lt (of_decide_eq_true cap)
      (parity_count_le List.nodup_range (by simpa using lt) t)
  · cases h with
    | zero => contradiction
    | succ h => exact dynamicBranches_sound hp List.nodup_range len hd (by simpa using lt) hs checks

def dynamicOne (ms : List Nat) (m script : Nat) (past : List Claim) (e : Entry) : Bool :=
  let s := e.claim
  test script past e.rules s.n s.d s.h (s.pools.take m) (sizes ms (s.pools.drop m))

theorem dynamicOne_sound {ms : List Nat} {m script : Nat} {e : Entry} {past : List Claim} (hp : Proven past)
    (ok : dynamicOne ms m script past e = true) : e.claim.Hard := by
  unfold dynamicOne at ok
  have s := test_sound hp ok
  rw [collapse, List.take_append_drop] at s
  exact s

/- A witness has a 21-bit header. It gives the counts of query labels,
   compression indices and image labels, the branch bit and an index
   into the supplied list of older claims. Each stored label uses six bits.
   No property of the decoder is assumed by the soundness theorem. -/
private def labels (n u : Nat) : List Nat :=
  (List.range n).map fun i => Nat.mod (Nat.shiftRight u (Nat.mul 6 i)) 64

private def unpack : Nat → Nat → List Witness
  | 0, _ => []
  | k+1, u =>
    let q := Nat.mod u 8
    let c := Nat.mod (Nat.shiftRight u 3) 8
    let w := Nat.mul (Nat.mod (Nat.shiftRight u 6) 64) 6
    let xs := Nat.shiftRight u 21
    let ys := Nat.shiftRight xs (Nat.mul 6 q)
    let zs := Nat.shiftRight ys (Nat.mul 6 c)
    ⟨Nat.mod (Nat.shiftRight u 12) 2 == 1, labels q xs,
     Nat.mod (Nat.shiftRight u 13) 256, labels c ys,
     Nat.mod zs (Nat.shiftLeft 1 w)⟩ ::
        unpack k (Nat.shiftRight zs w)

def unpackRules (r : Nat) := unpack (Nat.mod r 256) (Nat.shiftRight r 8)

theorem certify {h : Nat} (ms : List Nat) (m r script : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : dynamicOne ms m script (pastRows codes)
      ⟨(Scale.decode h).claim, unpackRules r⟩ = true) :
    Stamp h := ⟨dynamicOne_sound (e := ⟨(Scale.decode h).claim, unpackRules r⟩) hp.fact ok⟩

#print axioms certify
end HHW.Scale.Components
