import Boundary.Engine

namespace HHW.Boundary.Speed

/- Sealing each conclusion behind its short header lets the elaborator
   compose proofs without repeatedly opening the witness encodings. -/
open HHW.Lower

structure Stamp (h : Nat) : Prop where
  fact : (decode h).claim.Hard

def pastRows (codes : List Nat) := codes.map (fun r => (decode r).claim)
structure Bundle (codes : List Nat) : Prop where
  fact : Proven (pastRows codes)
theorem noClaims : Bundle [] := ⟨empty⟩
theorem link {h : Nat} {codes : List Nat} (hs : Stamp h) (hp : Bundle codes) :
    Bundle (h :: codes) := ⟨add hs.fact hp.fact⟩
theorem useRow (h r left right : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : checkOne left right (pastRows codes) ⟨(decode h).claim, (decode r).rules⟩ = true) :
    Stamp h := ⟨checkOne_sound (e := ⟨(decode h).claim, (decode r).rules⟩) hp.fact ok⟩

end HHW.Boundary.Speed
