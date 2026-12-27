import Scale43.KBase

/-!
The weighted check needs the parity count at several exterior cardinalities.
Use the packed binomial table and the verified inclusion-exclusion routine.
-/
namespace HHW.Scale.Weighted
open HHW.Lower.Kernel

def shortF (U : List Nat) (R : Pools) : SeqN :=
  fun d => Components.quick d (pack U) (R.map pack) []

theorem shortF_eq {U : List Nat} {R : Pools} {d : Nat}
    (hu : U.Nodup) (hn : U.length ≤ 46) (hd : d ≤ 15) :
    shortF U R d = F U R d := by
  have ok : Components.detached R [] := ⟨True.intro, by simp⟩
  simpa only [shortF, F, List.map_nil, List.flatten_nil, List.append_nil] using
    Components.quick_eq hu hn hd ok

#print axioms shortF_eq
end HHW.Scale.Weighted
