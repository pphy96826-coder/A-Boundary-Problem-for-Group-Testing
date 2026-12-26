import Lower.KernelPack
import Lower.KernelTable

namespace HHW.Lower.Kernel

/-- Inclusion-exclusion on sparse bitmasks. Removing a set of labels
    costs two bitwise operations, and cardinality is a single remainder. -/
def tally (t : Nat) : Nat → List Nat → Nat
  | available, [] => choose t (available % 63)
  | available, p :: ps => tally t available ps - tally t (diff available p) ps

theorem tally_eq {U : List Nat} {d : Nat} (R : List (List Nat))
    (hu : U.Nodup) (hn : U.length ≤ 27) (hd : d ≤ 10) :
    tally (table d) (pack U) (R.map pack) = count U d R := by
  induction R generalizing U with
  | nil =>
    rw [List.map_nil, tally, pack_mod hu hn, choose_eq hd hn]
    rfl
  | cons p R ih =>
    have small : (avoid U p).length ≤ 27 :=
      Nat.le_trans (List.length_filter_le _ U) hn
    rw [List.map_cons, tally, ← pack_avoid, ih hu hn, ih (U := avoid U p) (List.Pairwise.filter _ hu) small]
    have split := count_split U d R p
    omega

theorem tally_avoid {U : List Nat} {d : Nat} (R : List (List Nat))
    (hu : U.Nodup) (hn : U.length ≤ 27) (hd : d ≤ 10) (q : List Nat) :
    tally (table d) (diff (pack U) (pack q)) (R.map pack) = count (avoid U q) d R := by
  rw [← pack_avoid]
  exact tally_eq R (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ U) hn) hd

end HHW.Lower.Kernel
