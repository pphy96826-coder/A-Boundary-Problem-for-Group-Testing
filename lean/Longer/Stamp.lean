import Longer.Wide

namespace HHW.Longer.Wide

/- Sealing each conclusion behind its short header lets the elaborator
   compose proofs without repeatedly opening the witness encodings. -/
open HHW.Lower HHW.Boundary.Speed

structure Stamp (h : Nat) : Prop where
  fact : (decode31 h).claim.Hard

def pastRows (codes : List Nat) := codes.map (fun r => (decode31 r).claim)
structure Bundle (codes : List Nat) : Prop where
  fact : Proven (pastRows codes)
theorem noClaims : Bundle [] := ⟨empty⟩
theorem link {h : Nat} {codes : List Nat} (hs : Stamp h) (hp : Bundle codes) :
    Bundle (h :: codes) := ⟨add hs.fact hp.fact⟩
theorem useRow (h r left right : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : checkOne31 left right (pastRows codes) ⟨(decode31 h).claim, (decode31 r).rules⟩ = true) :
    Stamp h := ⟨checkOne_sound31 (e := ⟨(decode31 h).claim, (decode31 r).rules⟩) hp.fact ok⟩

end HHW.Longer.Wide
