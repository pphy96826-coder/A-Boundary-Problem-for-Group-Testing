import Lower.Checker

namespace HHW.Boundary
open Lower

/-- A short list occupies three length bits followed by five bits per item. -/
private def short (u : Nat) : List Nat :=
  (List.range (u % 8)).map fun i => (u >>> (3 + 5*i)) % 32

/-- Read one proposed lower-bound certificate entry. There is no trust
    in the encoding. Any natural number produces a candidate for the
    same universal soundness theorem, which checks all its details. -/
def decode (r : Nat) : Entry :=
  let n := r % 32
  let d := (r >>> 5) % 32
  let h := (r >>> 10) % 32
  let k := (r >>> 15) % 16
  let w := (r >>> 19) % 64
  let pools := (List.range k).map fun i => short (r >>> (25+28*i))
  let rules := (List.range w).map fun i =>
    let t := r >>> (25+28*k+(66+5*n)*i)
    (⟨t % 2 == 1, short (t >>> 1), (t >>> 29) % 16384,
      short (t >>> 43), (t >>> 66) % (2^(5*n))⟩ : Witness)
  ⟨⟨n, d, h, pools⟩, rules⟩

end HHW.Boundary
