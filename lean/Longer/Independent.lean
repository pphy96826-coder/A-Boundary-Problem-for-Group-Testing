import Longer.Profile

namespace HHW.Longer.Profile
open Lower Lower.Kernel Wide Boundary.Speed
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

def profile (u : Nat) : List Nat → Option Tally
  | [] => some ⟨0,0,0⟩
  | p :: P => add (u%63 - (diff u p)%63) (profile u P)

private theorem size_add (k : Nat) (t : Option Tally) : size (add k t) ≤ size t + 1 := by
  rcases t with _ | ⟨a,b,c⟩
  · simp [size, add]
  match k with
  | 0 | 1 | 2 | 3 | _+4 => simp [size, add] <;> omega

theorem size_le (u : Nat) (P : List Nat) : size (profile u P) ≤ P.length := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons p P ih => exact Nat.le_trans (size_add _ _) (Nat.succ_le_succ ih)

private def within (U p : List Nat) := U.filter fun x => x ∈ p

private theorem surviving {U : List Nat} (p : List Nat) (hu : U.Nodup) (hn : U.length ≤ 31) :
    pack U % 63 - diff (pack U) (pack p) % 63 = (within U p).length := by
  have len := (List.filter_append_perm (fun x => decide (x ∈ p)) U).length_eq
  rw [List.length_append] at len
  have eq : (fun x => !decide (x ∈ p)) = (fun x => decide (x ∉ p)) := by
    funext x; by_cases h : x ∈ p <;> simp [h]
  rw [eq] at len
  rw [← pack_avoid, pack_mod31 hu hn, pack_mod31 (X := avoid U p) (List.Pairwise.filter _ hu)
    (Nat.le_trans (List.length_filter_le _ U) hn)]
  unfold within avoid
  omega

theorem unchanged {U : List Nat} {p : List Nat} {P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 31) (s : Separate p P) :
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
    rw [List.map_cons, profile, profile, surviving (U := avoid U p) q (List.Pairwise.filter _ hu)
      (Nat.le_trans (List.length_filter_le _ U) hn), surviving q hu hn, keep,
      ih (fun r hr => s r (List.mem_cons_of_mem _ hr))]

theorem profile_count {U : List Nat} {d : Nat} {P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 31) (hd : 8 ≤ d ∧ d ≤ 10)
    (len : P.length ≤ 8) (g : Good P) :
    choose (table d (profile (pack U) (P.map pack))) (pack U % 63) =
      tally (table31 d) (pack U) (P.map pack) := by
  induction P generalizing U with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨ps,sp,g⟩ := g
    rw [List.length_cons] at len
    have h1 : (avoid U p).Nodup := List.Pairwise.filter _ hu
    have h2 : (avoid U p).length ≤ 31 := Nat.le_trans (List.length_filter_le _ U) hn
    have small : pack U % 63 - diff (pack U) (pack p) % 63 ≤ 3 := by
      rw [surviving p hu hn]
      apply Nat.le_trans _ ps
      apply List.Nodup.length_le_of_subset (show (within U p).Nodup from List.Pairwise.filter _ hu)
      exact fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have lim : pack U % 63 ≤ 31 := by rwa [pack_mod31 hu hn]
    have hle : diff (pack U) (pack p) % 63 ≤ pack U % 63 := by
      rw [← pack_avoid, pack_mod31 hu hn, pack_mod31 h1 h2]
      exact List.length_filter_le _ U
    have sz : size (profile (pack U) (P.map pack)) < 8 := by
      apply Nat.lt_of_le_of_lt (size_le ..)
      rw [List.length_map]
      omega
    rw [List.map_cons, profile, tally, digit_step hd lim small (Nat.sub_le _ _) sz,
      Nat.sub_sub_self hle, ← pack_avoid, ← ih hu hn (by omega) g, ← ih h1 h2 (by omega) g,
      unchanged hu hn sp]

def SplitPools (R P : List (List Nat)) : Prop :=
  P.length ≤ 8 ∧ Good P ∧ ∀ p ∈ R, Separate p P

def quick (d u : Nat) (R P : List Nat) := fastTally (table d (profile u P)) u R

theorem quick_eq {U : List Nat} {d : Nat} {R P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 31) (hd : 8 ≤ d ∧ d ≤ 10) (ok : SplitPools R P) :
    quick d (pack U) (R.map pack) (P.map pack) = count U d (R ++ P) := by
  rw [quick, fastTally_eq, ← tally_eq31 _ hu hn hd.2]
  induction R generalizing U with
  | nil => exact profile_count hu hn hd ok.1 ok.2.1
  | cons p R ih =>
    have ok' : SplitPools R P := ⟨ok.1, ok.2.1, fun q hq => ok.2.2 q (List.mem_cons_of_mem _ hq)⟩
    have x := ih (List.Pairwise.filter (fun a => decide (a ∉ p)) hu)
      (Nat.le_trans (List.length_filter_le _ U) hn) ok'
    change tally (table d (profile (pack (avoid U p)) (P.map pack))) (pack (avoid U p)) _ = _ at x
    rw [unchanged hu hn (ok.2.2 p List.mem_cons_self)] at x
    rw [List.cons_append, List.map_cons, List.map_cons, tally, tally, ← pack_avoid,
      ih hu hn ok', x]
    rfl

theorem quick_avoid {U : List Nat} {d : Nat} {R P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 31) (hd : 8 ≤ d ∧ d ≤ 10) (ok : SplitPools R P) (q : List Nat) :
    quick d (diff (pack U) (pack q)) (R.map pack) (P.map pack) = count (avoid U q) d (R ++ P) := by
  rw [← pack_avoid]
  exact quick_eq (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ U) hn) hd ok

end HHW.Longer.Profile
