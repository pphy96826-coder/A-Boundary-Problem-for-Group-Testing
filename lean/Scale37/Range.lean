import Scale.Checker
namespace HHW.Scale.Range
open Lower Lower.Kernel
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

/-- The largest required binomial coefficient is 511738760544.
    A 48-bit column leaves room for the high guard bit. -/
def slot (t i : Nat) := (t >>> (i*48)) % 2^48

def rangeTally (t : Nat) : Nat → List Nat → Nat
  | u, [] => slot t (u % 63)
  | u, p :: ps => rangeTally t u ps - rangeTally t (diff u p) ps

def table46 (d : Nat) : Nat :=
  match d with
  | 0 => 0x000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001_000000000001
  | 1 => 0x00000000002E_00000000002D_00000000002C_00000000002B_00000000002A_000000000029_000000000028_000000000027_000000000026_000000000025_000000000024_000000000023_000000000022_000000000021_000000000020_00000000001F_00000000001E_00000000001D_00000000001C_00000000001B_00000000001A_000000000019_000000000018_000000000017_000000000016_000000000015_000000000014_000000000013_000000000012_000000000011_000000000010_00000000000F_00000000000E_00000000000D_00000000000C_00000000000B_00000000000A_000000000009_000000000008_000000000007_000000000006_000000000005_000000000004_000000000003_000000000002_000000000001_000000000000
  | 2 => 0x00000000040B_0000000003DE_0000000003B2_000000000387_00000000035D_000000000334_00000000030C_0000000002E5_0000000002BF_00000000029A_000000000276_000000000253_000000000231_000000000210_0000000001F0_0000000001D1_0000000001B3_000000000196_00000000017A_00000000015F_000000000145_00000000012C_000000000114_0000000000FD_0000000000E7_0000000000D2_0000000000BE_0000000000AB_000000000099_000000000088_000000000078_000000000069_00000000005B_00000000004E_000000000042_000000000037_00000000002D_000000000024_00000000001C_000000000015_00000000000F_00000000000A_000000000006_000000000003_000000000001_000000000000_000000000000
  | 3 => 0x000000003B4C_00000000376E_0000000033BC_000000003035_000000002CD8_0000000029A4_000000002698_0000000023B3_0000000020F4_000000001E5A_000000001BE4_000000001991_000000001760_000000001550_000000001360_00000000118F_000000000FDC_000000000E46_000000000CCC_000000000B6D_000000000A28_0000000008FC_0000000007E8_0000000006EB_000000000604_000000000532_000000000474_0000000003C9_000000000330_0000000002A8_000000000230_0000000001C7_00000000016C_00000000011E_0000000000DC_0000000000A5_000000000078_000000000054_000000000038_000000000023_000000000014_00000000000A_000000000004_000000000001_000000000000_000000000000_000000000000
  | 4 => 0x000000027D71_000000024603_000000021247_00000001E212_00000001B53A_000000018B96_0000000164FE_00000001414B_000000012057_0000000101FD_00000000E619_00000000CC88_00000000B528_000000009FD8_000000008C78_000000007AE9_000000006B0D_000000005CC7_000000004FFB_00000000448E_000000003A66_00000000316A_000000002982_000000002297_000000001C93_000000001761_0000000012ED_000000000F24_000000000BF4_00000000094C_00000000071C_000000000555_0000000003E9_0000000002CB_0000000001EF_00000000014A_0000000000D2_00000000007E_000000000046_000000000023_00000000000F_000000000005_000000000001_000000000000_000000000000_000000000000_000000000000
  | 5 => 0x00000014EA82_00000012A47F_000000109238_0000000EB026_0000000CFAEC_0000000B6F56_0000000A0A58_00000008C90D_00000007A8B6_00000006A6B9_00000005C0A0_00000004F418_000000043EF0_000000039F18_0000000312A0_0000000297B7_000000022CAA_00000001CFE3_000000017FE8_000000013B5A_0000000100F4_00000000CF8A_00000000A608_000000008371_0000000066DE_000000004F7D_000000003C90_000000002D6C_000000002178_00000000182C_000000001110_000000000BBB_0000000007D2_000000000507_000000000318_0000000001CE_0000000000FC_00000000007E_000000000038_000000000015_000000000006_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000
  | 6 => 0x0000008EED23_0000007C48A4_0000006BB66C_0000005D0646_000000500B5A_000000449C04_0000003A91AC_00000031C89F_0000002A1FE9_000000237930_0000001DB890_00000018C478_000000148588_00000010E670_0000000DD3D0_0000000B3C19_000000090F6F_000000073F8C_00000005BFA4_00000004844A_000000038356_00000002B3CC_000000020DC4_000000018A53_000000012375_00000000D3F8_000000009768_0000000069FC_000000004884_000000003058_000000001F48_00000000138D_000000000BBB_0000000006B4_00000000039C_0000000001CE_0000000000D2_000000000054_00000000001C_000000000007_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | 7 => 0x00000330B8C8_000002B47024_00000248B9B8_000001EBB372_0000019BA818_000001570C14_0000011C7A68_000000EAB1C9_000000C091E0_0000009D18B0_0000007F6020_000000669BA8_000000521620_000000412FB0_000000335BE0_000000281FC7_0000001F1058_00000017D0CC_000000121128_0000000D8CDE_0000000A0988_0000000755BC_0000000547F8_00000003BDA5_000000029A30_00000001C638_000000012ED0_00000000C4D4_000000007C50_000000004BF8_000000002CB0_000000001923_000000000D68_0000000006B4_000000000318_00000000014A_000000000078_000000000024_000000000008_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | 8 => 0x00000F8D84CF_00000CD914AB_00000A905AF3_000008A4A781_00000708FF69_000005B1F355_0000049578ED_000003AAC724_000002EA3544_0000024D1C94_000001CDBC74_0000016720CC_000001150AAC_000000D3DAFC_000000A07F1C_000000785F55_000000594EFD_000000417E31_0000002F6D09_00000021E02B_00000017D6A3_0000001080E7_0000000B38EF_000000077B4A_00000004E11A_000000031AE2_00000001EC12_00000001273E_00000000AAEE_000000005EF6_000000003246_000000001923_000000000BBB_000000000507_0000000001EF_0000000000A5_00000000002D_000000000009_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | 9 => 0x000041AADB6A_000034D1C6BF_00002A416BCC_0000219CC44B_00001A93C4E2_000014E1D18D_0000104C58A0_00000CA1917C_000009B75C38_0000076A3FA4_0000059C8330_000004356264_0000032057B8_0000024C7CBC_000001ABFDA0_000001339E4B_000000DA4F4E_00000098D11D_000000696414_0000004783E9_0000002FAD46_0000001F2C5F_00000013F370_0000000C7826_00000007970C_000000047C2A_000000029018_0000000168DA_00000000BDEC_000000005EF6_000000002CB0_00000000138D_0000000007D2_0000000002CB_0000000000DC_000000000037_00000000000A_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | 10 => 0x0000F2F82BD5_0000BE266516_000093E4F94A_0000724834FF_000057B4701D_000042D29E90_0000328645F0_000025E4B474_00001C2D583C_000014C31898_00000F269568_00000AF13304_000007D0DB4C_000005845E90_000003D860F0_000002A4C2A5_000001CA7357_00000131A23A_000000C83E26_00000080BA3D_000000510CF7_00000031E098_0000001DED28_000000117502_00000009DDF6_0000000561CC_00000002D1B4_0000000168DA_00000000AAEE_000000004BF8_000000001F48_000000000BBB_0000000003E9_00000000011E_000000000042_00000000000B_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | 11 => 0x00031B2C325C_00025D05CD46_0001C920D3FC_000156D89EFD_0000FF242EE0_0000BC519050_000089CB4A60_000063E695EC_000047B93DB0_000032F62518_000023CF8FB0_000018DE5CAC_0000110D8160_00000B8922D0_000007B0C1E0_0000050BFF3B_000003418BE4_0000020FE9AA_00000147AB84_000000C6F147_00000075E450_0000004403B8_000000261690_00000014A18E_0000000AC398_0000000561CC_000000029018_00000001273E_000000007C50_000000003058_000000001110_000000000555_00000000016C_00000000004E_00000000000C_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | 12 => 0x00090F40E837_0006B23B1AF1_0004E91A46F5_00039241A7F8_0002931D7918_0001D6CBE8C8_00014D009E68_0000E91A087C_0000A160CACC_00006E6AA5B4_00004A9B1604_000031BCB958_000020AF37F8_000015261528_00000D755348_00000869540D_00000527C829_00000317DE7F_000001D032FB_0000010941B4_000000935D64_0000004F59AC_00000029431C_00000014A18E_00000009DDF6_000000047C2A_00000001EC12_00000000C4D4_000000004884_00000000182C_00000000071C_0000000001C7_00000000005B_00000000000D_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | 13 => 0x0017B1BD7306_0010FF825815_000C16681120_000884266928_0005F108F010_00041A3D0748_0002CD3C68E0_0001E4226064_000142C19598_0000D456EFE4_000089BBD9E0_000057FF2088_0000374FE890_00002229D368_000014B48020_00000C4B2C13_0000072363EA_0000040B856B_0000023B5270_0000013210BC_0000009EB358_0000004F59AC_000000261690_000000117502_00000007970C_000000031AE2_000000012ED0_0000000069FC_000000002178_00000000094C_000000000230_000000000069_00000000000E_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | 14 => 0x0037D9D0D845_0026DA4E8030_001AC3E66F10_00123FC005E8_000C4EB715D8_0008347A0E90_0005673DA5B0_0003831B454C_00024059AFB4_00016C02BFD0_0000E246E5F0_00008A47C568_000052F7DCD8_000030CE0970_00001C198950_00000FCE5D3D_000008AAF953_0000049F73E8_000002642178_0000013210BC_000000935D64_0000004403B8_0000001DED28_0000000C7826_00000004E11A_00000001C638_000000009768_000000002D6C_000000000BF4_0000000002A8_000000000078_00000000000F_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | 15 => 0x00772601CD60_00504BB34D30_003587CCDE20_0023480CD838_0016F955C260_000EC4DBB3D0_00095D9E0E20_0005DA82C8D4_00039A291920_00022E265950_00014BDF7360_0000C197ADF8_00006E9FD120_00003DD1C7B0_000021B83E60_000011E9E123_0000093EE7D0_0000049F73E8_0000023B5270_0000010941B4_00000075E450_00000031E098_00000013F370_000000077B4A_000000029A30_00000000D3F8_000000003C90_000000000F24_000000000330_000000000088_000000000010_000000000001_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000_000000000000
  | _ => 0

/-- The 752 digits are checked by Pascal's recurrence. -/
private theorem firstRow :
    (List.range 47).all (fun i => slot (table46 0) i == 1) = true := by
  decide +kernel

private theorem rowSteps :
    (List.range 15).all (fun k =>
      slot (table46 (k+1)) 0 == 0 &&
      (List.range 46).all (fun j =>
        slot (table46 (k+1)) (j+1) ==
          slot (table46 (k+1)) j + slot (table46 k) j)) = true := by
  decide +kernel

theorem slot_eq46 {d i : Nat} (hd : d ≤ 15) (hi : i ≤ 46) :
    slot (table46 d) i = binom i d := by
  have zero (j : Nat) (hj : j ≤ 46) : slot (table46 0) j = binom j 0 := by
    rw [binom_zero]
    exact eq_of_beq (List.all_eq_true.mp firstRow j (List.mem_range.mpr (by omega)))
  induction i generalizing d with
  | zero =>
    cases d with
    | zero => exact zero _ hi
    | succ k =>
      have v := List.all_eq_true.mp rowSteps k (List.mem_range.mpr (by omega))
      rw [binom_zero_succ]
      exact eq_of_beq (Bool.and_eq_true_iff.mp v).1
  | succ i ih =>
    cases d with
    | zero => exact zero _ hi
    | succ k =>
      have v := List.all_eq_true.mp rowSteps k (List.mem_range.mpr (by omega))
      have e := eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2 i
        (List.mem_range.mpr (by omega)))
      rw [e, binom_succ, ih hd (by omega), ih (show k ≤ 15 by omega) (by omega)]

theorem rangeTally_eq46 {U : List Nat} {d : Nat} (R : List (List Nat))
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) :
    rangeTally (table46 d) (pack U) (R.map pack) = count U d R := by
  induction R generalizing U with
  | nil =>
    rw [List.map_nil, rangeTally, pack_mod hu (by omega), slot_eq46 hd hn]
    rfl
  | cons p R ih =>
    have small : (avoid U p).length ≤ 46 :=
      Nat.le_trans (List.length_filter_le _ U) hn
    rw [List.map_cons, rangeTally, ← pack_avoid, ih hu hn, ih (U := avoid U p) (List.Pairwise.filter _ hu) small]
    have split := count_split U d R p
    omega

theorem rangeTally_avoid46 {U : List Nat} {d : Nat} (R : List (List Nat))
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) (q : List Nat) :
    rangeTally (table46 d) (diff (pack U) (pack q)) (R.map pack) = count (avoid U q) d R := by
  rw [← pack_avoid]
  exact rangeTally_eq46 R (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ U) hn) hd

private def td (u q : Nat) := Nat.xor u (Nat.land u q)
private def t0 (t u : Nat) : Nat := Nat.mod (Nat.shiftRight t (Nat.mul (Nat.mod u 63) 48)) 281474976710656
private def t1 (t u p0 : Nat) : Nat := Nat.sub (t0 t u ) (t0 t (td u p0) )
private def t2 (t u p0 p1 : Nat) : Nat := Nat.sub (t1 t u p1) (t1 t (td u p0) p1)
private def t3 (t u p0 p1 p2 : Nat) : Nat := Nat.sub (t2 t u p1 p2) (t2 t (td u p0) p1 p2)
private def t4 (t u p0 p1 p2 p3 : Nat) : Nat := Nat.sub (t3 t u p1 p2 p3) (t3 t (td u p0) p1 p2 p3)
private def t5 (t u p0 p1 p2 p3 p4 : Nat) : Nat := Nat.sub (t4 t u p1 p2 p3 p4) (t4 t (td u p0) p1 p2 p3 p4)
private def t6 (t u p0 p1 p2 p3 p4 p5 : Nat) : Nat := Nat.sub (t5 t u p1 p2 p3 p4 p5) (t5 t (td u p0) p1 p2 p3 p4 p5)
private def t7 (t u p0 p1 p2 p3 p4 p5 p6 : Nat) : Nat := Nat.sub (t6 t u p1 p2 p3 p4 p5 p6) (t6 t (td u p0) p1 p2 p3 p4 p5 p6)
private def t8 (t u p0 p1 p2 p3 p4 p5 p6 p7 : Nat) : Nat := Nat.sub (t7 t u p1 p2 p3 p4 p5 p6 p7) (t7 t (td u p0) p1 p2 p3 p4 p5 p6 p7)
private def t9 (t u p0 p1 p2 p3 p4 p5 p6 p7 p8 : Nat) : Nat := Nat.sub (t8 t u p1 p2 p3 p4 p5 p6 p7 p8) (t8 t (td u p0) p1 p2 p3 p4 p5 p6 p7 p8)
private def t10 (t u p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Nat) : Nat := Nat.sub (t9 t u p1 p2 p3 p4 p5 p6 p7 p8 p9) (t9 t (td u p0) p1 p2 p3 p4 p5 p6 p7 p8 p9)
private def t11 (t u p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Nat) : Nat := Nat.sub (t10 t u p1 p2 p3 p4 p5 p6 p7 p8 p9 p10) (t10 t (td u p0) p1 p2 p3 p4 p5 p6 p7 p8 p9 p10)

def accelerated (t u : Nat) : List Nat → Nat
  | [] => t0 t u 
  | [p0] => t1 t u p0
  | [p0, p1] => t2 t u p0 p1
  | [p0, p1, p2] => t3 t u p0 p1 p2
  | [p0, p1, p2, p3] => t4 t u p0 p1 p2 p3
  | [p0, p1, p2, p3, p4] => t5 t u p0 p1 p2 p3 p4
  | [p0, p1, p2, p3, p4, p5] => t6 t u p0 p1 p2 p3 p4 p5
  | [p0, p1, p2, p3, p4, p5, p6] => t7 t u p0 p1 p2 p3 p4 p5 p6
  | [p0, p1, p2, p3, p4, p5, p6, p7] => t8 t u p0 p1 p2 p3 p4 p5 p6 p7
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8] => t9 t u p0 p1 p2 p3 p4 p5 p6 p7 p8
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] => t10 t u p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  | [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] => t11 t u p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  | ps => rangeTally t u ps

theorem accelerated_eq (t u : Nat) (ps : List Nat) :
    accelerated t u ps = rangeTally t u ps := by
  unfold accelerated
  split <;> rfl

/- Forty-seven 48-bit columns with independent guard bits. -/
def H : Nat := 0x800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000_800000000000
def L : Nat := 0x7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF_7FFFFFFFFFFF

def packedDiff (t s : Nat) : Nat :=
  ((H ||| (L &&& t)) - (L &&& s)) &&& L

def step (t k : Nat) : Nat := packedDiff t (t <<< (48 * k))

private theorem masks_ok :
    (List.range 47).all (fun i => decide (
      slot H i = 2^47 ∧ slot L i = 2^47 - 1 ∧
      L % 2^(i*48) ≤ H % 2^(i*48))) = true := by
  decide +kernel

private theorem masks_at {i : Nat} (hi : i ≤ 46) :
    slot H i = 2^47 ∧ slot L i = 2^47 - 1 ∧
    L % 2^(i*48) ≤ H % 2^(i*48) :=
  of_decide_eq_true (List.all_eq_true.mp masks_ok i (List.mem_range.mpr (Nat.lt_succ_of_le hi)))

private theorem le_left_or (x y : Nat) : x ≤ x ||| y :=
  Nat.le_of_testBit fun j hj => by simp [hj]

private theorem choose_and (x y i : Nat) :
    slot (x &&& y) i = slot x i &&& slot y i := by
  change ((x &&& y) >>> (i*48)) % 2^48 =
    ((x >>> (i*48)) % 2^48) &&& ((y >>> (i*48)) % 2^48)
  rw [Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

private theorem choose_or (x y i : Nat) :
    slot (x ||| y) i = slot x i ||| slot y i := by
  change ((x ||| y) >>> (i*48)) % 2^48 =
    ((x >>> (i*48)) % 2^48) ||| ((y >>> (i*48)) % 2^48)
  rw [Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

private theorem div_sub_no_borrow {n m b : Nat} (pos : 0 < b) (le : m ≤ n)
    (rem : m % b ≤ n % b) : (n - m) / b = n / b - m / b := by
  have decomp : n - m = n % b - m % b + b * (n / b - m / b) := by
    have divs := Nat.mul_le_mul_left b (Nat.div_le_div_right (c := b) le)
    rw [Nat.mul_sub_left_distrib]
    have dn := Nat.mod_add_div n b
    have dm := Nat.mod_add_div m b
    omega
  rw [decomp, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt, Nat.zero_add]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt n pos)

private theorem choose_sub {n m i : Nat} (le : m ≤ n)
    (rem : m % 2^(i*48) ≤ n % 2^(i*48))
    (col : slot m i ≤ slot n i) :
    slot (n - m) i = slot n i - slot m i := by
  unfold slot at *
  simp only [Nat.shiftRight_eq_div_pow] at *
  rw [div_sub_no_borrow (Nat.two_pow_pos _) le rem]
  have divs := Nat.div_le_div_right (c := 2^(i*48)) le
  omega

variable {i k t s : Nat}

/-- Each output is a 47-bit column, regardless of the input columns. -/
theorem choose_packedDiff_lt (hi : i ≤ 46) :
    slot (packedDiff t s) i < 2^47 := by
  rw [packedDiff, choose_and, (masks_at hi).2.1, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- A single column depends only on the corresponding input columns.
    No ordering or size hypothesis is required of any other column. -/
theorem choose_packedDiff (hi : i ≤ 46)
    (le : slot s i ≤ slot t i) (lt : slot t i < 2^47) :
    slot (packedDiff t s) i = slot t i - slot s i := by
  obtain ⟨high, low, mask_rem⟩ := masks_at hi
  have global_le : L &&& s ≤ H ||| (L &&& t) :=
    Nat.le_trans Nat.and_le_left (Nat.le_trans (show L ≤ H by decide +kernel) (le_left_or _ _))
  have local_le :
      (L &&& s) % 2^(i*48) ≤ (H ||| (L &&& t)) % 2^(i*48) := by
    rw [Nat.and_mod_two_pow, Nat.or_mod_two_pow]
    exact Nat.le_trans Nat.and_le_left (Nat.le_trans mask_rem (le_left_or _ _))
  have lhs : slot (H ||| (L &&& t)) i = slot t i + 2^47 := by
    rw [choose_or, choose_and, high, low, Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt lt, Nat.or_comm, Nat.or_two_pow_eq_add_of_lt lt]
  have rhs : slot (L &&& s) i = slot s i := by
    rw [choose_and, low, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le lt)]
  have col : slot (L &&& s) i ≤ slot (H ||| (L &&& t)) i := by
    rw [lhs, rhs]
    omega
  rw [packedDiff, choose_and, low, Nat.and_two_pow_sub_one_eq_mod,
    choose_sub global_le local_le col, lhs, rhs]
  omega

theorem choose_shift (hk : k ≤ i) :
    slot (t <<< (48*k)) i = slot t (i-k) := by
  unfold slot
  rw [show i*48 = 48*k + (i-k)*48 by omega, Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

theorem choose_step (hi : i ≤ 46) (hk : k ≤ i)
    (le : slot t (i-k) ≤ slot t i) (lt : slot t i < 2^47) :
    slot (step t k) i = slot t i - slot t (i-k) := by
  rw [step, choose_packedDiff hi _ lt, choose_shift hk]
  rwa [choose_shift hk]

theorem choose_step_lt (hi : i ≤ 46) : slot (step t k) i < 2^47 :=
  choose_packedDiff_lt hi

end HHW.Scale.Range

namespace HHW.Scale.Range.Dynamic
open Lower Lower.Kernel Boundary.Speed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-!
Evaluate the independent suffix in parallel on all possible universe sizes.
The recurrence uses one guarded subtraction per pool. No profile enumeration
or bound on the number and sizes of independent pools is required.
-/

def Separate (p : List Nat) (P : List (List Nat)) : Prop :=
  ∀ q ∈ P, ∀ a ∈ q, a ∉ p

def Good : List (List Nat) → Prop
  | [] => True
  | p :: P => Separate p P ∧ Good P

def good : List (List Nat) → Bool
  | [] => true
  | p :: P => decide (∀ q ∈ P, ∀ a ∈ q, a ∉ p) && good P

theorem good_sound {P : List (List Nat)} (h : good P = true) : Good P := by
  induction P with
  | nil => exact True.intro
  | cons p P ih =>
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp h
    have sep := of_decide_eq_true l
    exact ⟨sep, ih r⟩

/-- Apply one difference operator for each disjoint, active pool.
    Even an empty active pool is handled by a difference at offset zero. -/
def prep (t u : Nat) : List Nat → Nat
  | [] => t
  | p :: P => step (prep t u P) (u % 63 - diff u p % 63)

private theorem table_lt :
    (List.range 16).all (fun d =>
      (List.range 47).all (fun i => decide (slot (table46 d) i < 2^47))) = true := by
  decide +kernel

theorem prep_lt {d i : Nat} (hd : d ≤ 15) (hi : i ≤ 46) (u : Nat) (P : List Nat) :
    slot (prep (table46 d) u P) i < 2^47 := by
  cases P with
  | nil =>
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp table_lt d (List.mem_range.mpr (Nat.lt_succ_of_le hd)))
      i (List.mem_range.mpr (Nat.lt_succ_of_le hi)))
  | cons p P => exact choose_step_lt hi

private theorem card {X : List Nat} (hx : X.Nodup) (hlen : X.length ≤ 46) :
    pack X % 63 = X.length :=
  Scale.pack_mod hx (by omega)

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

theorem unchanged {U : List Nat} {p : List Nat} {P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 46) (s : Separate p P) (t : Nat) :
    prep t (pack (avoid U p)) (P.map pack) = prep t (pack U) (P.map pack) := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    have keep : ((avoid U p).filter fun x => x ∈ q) = (U.filter fun x => x ∈ q) := by
      unfold avoid
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h : x ∈ q
      · simp [h, s q List.mem_cons_self x h]
      · simp [h]
    rw [List.map_cons, prep, prep, surviving (U := avoid U p) q (List.Pairwise.filter _ hu)
      (Nat.le_trans (List.length_filter_le _ U) hn), surviving q hu hn, keep,
      ih (fun r hr => s r (List.mem_cons_of_mem _ hr))]

theorem prep_count {U : List Nat} {d : Nat} {P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) (g : Good P) :
    slot (prep (table46 d) (pack U) (P.map pack)) (pack U % 63) = count U d P := by
  induction P generalizing U with
  | nil =>
    rw [List.map_nil, prep, card hu hn, slot_eq46 hd hn]
    rfl
  | cons p P ih =>
    obtain ⟨sp, gp⟩ := g
    have h1 : (avoid U p).Nodup := List.Pairwise.filter _ hu
    have h2 : (avoid U p).length ≤ 46 := Nat.le_trans (List.length_filter_le _ U) hn
    have lim : pack U % 63 ≤ 46 := by rwa [card hu hn]
    have hle : diff (pack U) (pack p) % 63 ≤ pack U % 63 := by
      rw [← pack_avoid, card hu hn, card h1 h2]
      exact List.length_filter_le _ U
    have neg := ih h1 h2 gp
    rw [unchanged hu hn sp] at neg
    have total := ih hu hn gp
    have split := count_split U d P p
    rw [List.map_cons, prep, choose_step lim (Nat.sub_le _ _) _ (prep_lt hd lim _ _)]
    · rw [Nat.sub_sub_self hle, ← pack_avoid, neg, total]
      omega
    · rw [Nat.sub_sub_self hle, ← pack_avoid, neg, total]
      omega

def SplitPools (R P : List (List Nat)) : Prop :=
  Good P ∧ ∀ p ∈ R, Separate p P

def quick (d u : Nat) (R P : List Nat) := accelerated (prep (table46 d) u P) u R

theorem quick_eq {U : List Nat} {d : Nat} {R P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) (ok : SplitPools R P) :
    quick d (pack U) (R.map pack) (P.map pack) = count U d (R ++ P) := by
  rw [quick, accelerated_eq]
  induction R generalizing U with
  | nil => exact prep_count hu hn hd ok.1
  | cons p R ih =>
    have ok' : SplitPools R P := ⟨ok.1, fun q hq => ok.2 q (List.mem_cons_of_mem _ hq)⟩
    have x := ih (List.Pairwise.filter (fun a => decide (a ∉ p)) hu)
      (Nat.le_trans (List.length_filter_le _ U) hn) ok'
    change rangeTally (prep (table46 d) (pack (avoid U p)) (P.map pack)) (pack (avoid U p)) _ = _ at x
    rw [unchanged hu hn (ok.2 p List.mem_cons_self)] at x
    rw [List.cons_append, List.map_cons, rangeTally, ← pack_avoid, ih hu hn ok', x]
    have split := count_split U d (R ++ P) p
    unfold avoid at split
    omega

theorem quick_avoid {U : List Nat} {d : Nat} {R P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) (ok : SplitPools R P) (q : List Nat) :
    quick d (diff (pack U) (pack q)) (R.map pack) (P.map pack) = count (avoid U q) d (R ++ P) := by
  rw [← pack_avoid]
  exact quick_eq (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ U) hn) hd ok

/-- The low sixteen bits give a suggested modulus. Each hint then has
    an eight-bit slot. The indicated test is checked on every use. -/
def route (hint key : Nat) : Nat :=
  Nat.mod (Nat.shiftRight hint (Nat.add 16 (Nat.mul 8 (Nat.mod key (Nat.mod hint 65536))))) 256

def look (left right : Nat) (ws : List Witness) (u d : Nat)
    (r p : List Nat) (total half lo hi : Nat) : Bool :=
  match route left lo with
  | 0 =>
    match route right hi with
    | 0 => false
    | 1 => decide (half < quick d (diff u hi) r p)
    | i+2 => byIndex ws i lo hi
  | 1 => decide (quick d (diff u lo) r p + half < total)
  | i+2 => byIndex ws i lo hi

private def acceptance (ws : List Witness) (u d : Nat) (r p : List Nat)
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (quick d (diff u lo) r p + half < total) ||
  decide (half < quick d (diff u hi) r p)

theorem look_sound {left right : Nat} {ws : List Witness} {u d : Nat}
    {r p : List Nat} {total half lo hi : Nat}
    (ok : look left right ws u d r p total half lo hi = true) :
    acceptance ws u d r p total half lo hi = true := by
  unfold look at ok
  simp only [acceptance, Bool.or_eq_true]
  split at ok
  · split at ok
    · contradiction
    · exact .inr ok
    · exact .inl (.inl (byIndex_sound ok))
  · exact .inl (.inr ok)
  · exact .inl (.inl (byIndex_sound ok))

def dynamicBranches (left right : Nat) (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R P : List (List Nat)) (total : Nat) : Bool :=
  ws.all (fun w => Scale.checkWitness w past h U d (R ++ P)) &&
    Lower.Kernel.cover U (R ++ P) (look left right ws (pack U) d (R.map pack) (P.map pack) total (2 ^ h))

theorem dynamicBranches_sound {left right : Nat} {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R P : List (List Nat)}
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15)
    (hs : SplitPools R P)
    (ok : dynamicBranches left right past ws h U d R P (count U d (R ++ P)) = true) :
    ¬ Solve (h+1) U d (R ++ P) := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, hl, hh, b⟩ := Lower.Kernel.cover_sound covered hr canon
  have blocked := look_sound b
  simp only [acceptance, Bool.or_eq_true, decide_eq_true_eq, quick_avoid hu hn hd hs] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact witness_sound hp (List.all_eq_true.mp checked w hw)
      (blocks_sound hit) hl hh tr
  · have bound := count_le hu (tr.pos hl)
    rw [count_split U d (R ++ P) lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (count_le (List.Pairwise.filter _ hu) (tr.neg hh))

def test (left right : Nat) (past : List Claim) (ws : List Witness)
    (n d h : Nat) (R P : List (List Nat)) : Bool :=
  let U := List.range n
  let total := quick d (pack U) (R.map pack) (P.map pack)
  decide (n ≤ 46 ∧ d ≤ 15) &&
    (good P && decide (∀ p ∈ R, ∀ q ∈ P, ∀ a ∈ q, a ∉ p)) &&
    (decide (2 ^ h < total) ||
      match h with
      | 0 => false
      | h+1 => dynamicBranches left right past ws h U d R P total)

theorem test_sound {left right : Nat} {past : List Claim} {ws : List Witness}
    {n d h : Nat} {R P : List (List Nat)} (hp : Proven past)
    (ok : test left right past ws n d h R P = true) :
    ¬ Solve h (List.range n) d (R ++ P) := by
  unfold test at ok
  obtain ⟨params, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small, packOk⟩ := Bool.and_eq_true_iff.mp params
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  obtain ⟨g, split⟩ := Bool.and_eq_true_iff.mp packOk
  have disj := of_decide_eq_true split
  have hs : SplitPools R P := ⟨good_sound g, disj⟩
  have len : (List.range n).length ≤ 46 := by simpa
  rw [quick_eq List.nodup_range len hd hs] at pass
  rcases Bool.or_eq_true_iff.mp pass with cap | checks
  · exact Claim.capacity (s := ⟨n,d,h,R ++ P⟩) (of_decide_eq_true cap)
  · cases h with
    | zero => contradiction
    | succ h => exact dynamicBranches_sound hp List.nodup_range len hd hs checks

def dynamicOne (m left right : Nat) (past : List Claim) (e : Entry) : Bool :=
  let s := e.claim
  test left right past e.rules s.n s.d s.h (s.pools.take m) (s.pools.drop m)

theorem dynamicOne_sound {m left right : Nat} {e : Entry} {past : List Claim} (hp : Proven past)
    (ok : dynamicOne m left right past e = true) : e.claim.Hard := by
  unfold dynamicOne at ok
  have s := test_sound hp ok
  rw [List.take_append_drop] at s
  exact s

theorem useDynamic (m h r left right : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : dynamicOne m left right (pastRows codes) ⟨(Scale.decode h).claim, (Scale.decode r).rules⟩ = true) :
    Stamp h := ⟨dynamicOne_sound (e := ⟨(Scale.decode h).claim, (Scale.decode r).rules⟩) hp.fact ok⟩

end HHW.Scale.Range.Dynamic
