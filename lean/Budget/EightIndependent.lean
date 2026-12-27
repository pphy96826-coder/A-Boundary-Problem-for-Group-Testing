import Budget.EightTable

namespace HHW.Budget.Eight.Table
open Lower Lower.Kernel
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def Separate (p : List Nat) (P : List (List Nat)) : Prop :=
  ∀ q ∈ P, ∀ a ∈ q, a ∉ p

def Good : List (List Nat) → Prop
  | [] => True
  | p :: P => p.length ≤ 3 ∧ Separate p P ∧ Good P

def good : List (List Nat) → Bool
  | [] => true
  | p :: P => decide (p.length ≤ 3 ∧ ∀ q ∈ P, ∀ a ∈ q, a ∉ p) && good P

theorem good_sound {P : List (List Nat)} (h : good P = true) : Good P := by
  induction P with
  | nil => exact True.intro
  | cons p P ih =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨lp, sp⟩ := of_decide_eq_true l
    exact ⟨lp, sp, ih r⟩

def profile (u : Nat) : List Nat → Nat
  | [] => 0
  | p :: P => Nat.add (profile u P) (slot (Nat.mod (Nat.land u p) 63))

private def within (U p : List Nat) := U.filter fun x => x ∈ p

private theorem packed (U p : List Nat) : pack (within U p) = (pack U &&& pack p) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, bit_pack_iff, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rintro ⟨a, h, rfl⟩
    obtain ⟨ha, hp⟩ := List.mem_filter.mp h
    exact ⟨bit_pack.mpr ha, bit_pack.mpr (of_decide_eq_true hp)⟩
  · rintro ⟨hu, hp⟩
    obtain ⟨a, ha, rfl⟩ := bit_pack_iff.mp hu
    exact ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true (bit_pack.mp hp)⟩, rfl⟩

private theorem surviving {U : List Nat} (p : List Nat) (hu : U.Nodup) (hn : U.length ≤ 27) :
    (pack U &&& pack p) % 63 = (within U p).length := by
  rw [← packed]
  exact pack_mod (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ U) hn)

private theorem remaining {U : List Nat} (p : List Nat) (hu : U.Nodup) (hn : U.length ≤ 27) :
    pack U % 63 = (within U p).length + pack (avoid U p) % 63 := by
  have len := (List.filter_append_perm (fun x => decide (x ∈ p)) U).length_eq
  rw [List.length_append] at len
  have eq : (fun x => !decide (x ∈ p)) = (fun x => decide (x ∉ p)) := by
    funext x; by_cases h : x ∈ p <;> simp [h]
  rw [eq] at len
  rw [pack_mod hu hn, pack_mod (X := avoid U p) (List.Pairwise.filter _ hu)
    (Nat.le_trans (List.length_filter_le _ U) hn)]
  exact len.symm

theorem unchanged {U : List Nat} {p : List Nat} {P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 27) (s : Separate p P) :
    profile (pack (avoid U p)) (P.map pack) = profile (pack U) (P.map pack) := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    have keep : within (avoid U p) q = within U q := by
      unfold within avoid
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h : x ∈ q
      · simp [h, s q List.mem_cons_self x h]
      · simp [h]
    rw [List.map_cons, profile, profile]
    change profile _ _ + slot ((pack (avoid U p) &&& pack q) % 63) =
      profile _ _ + slot ((pack U &&& pack q) % 63)
    rw [surviving (U := avoid U p) q (List.Pairwise.filter _ hu)
      (Nat.le_trans (List.length_filter_le _ U) hn), surviving q hu hn, keep,
      ih (fun r hr => s r (List.mem_cons_of_mem _ hr))]

theorem profile_count {U : List Nat} {d : Nat} {P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 27) (hd : 1 ≤ d ∧ d ≤ 8)
    (len : P.length ≤ 8) (g : Good P) :
    admissible P.length (profile (pack U) (P.map pack)) ∧
    sample (block d P.length) (profile (pack U) (P.map pack)) (pack U % 63) =
      tally (table d) (pack U) (P.map pack) := by
  induction P generalizing U with
  | nil =>
    constructor
    · exact .inr (by simp [profile])
    · rw [List.map_nil, List.length_nil, block, profile, tally]
      unfold sample
      change (table d >>> (0 + pack U%63 * 32)) % 4294967296 = _
      rw [Nat.zero_add]
      rfl
  | cons p P ih =>
    obtain ⟨ps,sp,g⟩ := g
    rw [List.length_cons] at len
    have h1 : (avoid U p).Nodup := List.Pairwise.filter _ hu
    have h2 : (avoid U p).length ≤ 27 := Nat.le_trans (List.length_filter_le _ U) hn
    have small : (pack U &&& pack p) % 63 ≤ 3 := by
      rw [surviving p hu hn]
      apply Nat.le_trans _ ps
      apply List.Nodup.length_le_of_subset (show (within U p).Nodup from List.Pairwise.filter _ hu)
      exact fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have lim : pack U % 63 ≤ 27 := by rwa [pack_mod hu hn]
    have part : pack U % 63 =
        (pack U &&& pack p) % 63 + pack (avoid U p) % 63 := by
      rw [surviving p hu hn]
      exact remaining p hu hn
    have sub : pack U % 63 - (pack U &&& pack p) % 63 = pack (avoid U p) % 63 := by omega
    obtain ⟨ha, h⟩ := ih hu hn (by omega) g
    have h' := (ih h1 h2 (by omega) g).2
    rw [unchanged hu hn sp] at h'
    rw [List.length_cons, List.map_cons, profile, tally]
    constructor
    · exact advance ha small
    · change sample (block d (P.length+1))
        (profile (pack U) (P.map pack) + slot ((pack U &&& pack p) % 63)) _ = _
      rw [step hd len ha lim small (by omega), sub, h, h', ← pack_avoid]

/- Pools in R may overlap freely with each other and with pools in P.
   We only require pairwise disjointness within the final list P. -/
def mix (f : Nat → Nat) : Nat → List Nat → Nat
  | u, [] => f u
  | u, p :: R => mix f u R - mix f (diff u p) R

def lookup (d : Nat) (P : List Nat) (u : Nat) :=
  sample (block d P.length) (profile u P) (u%63)

theorem mixed {U : List Nat} {d : Nat} (R P : List (List Nat))
    (hu : U.Nodup) (hn : U.length ≤ 27) (hd : 1 ≤ d ∧ d ≤ 8)
    (len : P.length ≤ 8) (g : Good P) :
    mix (lookup d (P.map pack)) (pack U) (R.map pack) = count U d (R ++ P) := by
  rw [← tally_eq _ hu hn (show d ≤ 10 by omega)]
  induction R generalizing U with
  | nil =>
    rw [List.nil_append, List.map_nil, mix, lookup, List.length_map]
    exact (profile_count hu hn hd len g).2
  | cons p R ih =>
    rw [List.cons_append, List.map_cons, List.map_cons, mix, tally, ← pack_avoid,
      ih hu hn, ih (U := avoid U p) (List.Pairwise.filter _ hu)
        (Nat.le_trans (List.length_filter_le _ U) hn)]

end HHW.Budget.Eight.Table
