import Budget.EightBounds
import Budget.EightChecker

namespace HHW.Budget.Eight
open Lower (Claim Witness)
open Lower.Kernel

/- A cell contains either a short list or a 26-bit mask. Explicit list
   fields are little-endian with five bits per item. Every candidate
   witness and every link to an earlier proof is checked after decoding. -/
private def items (x k : Nat) : List Nat :=
  (List.range k).map fun i => (x >>> (5*i)) % 32

private def pool (x : Nat) : List Nat :=
  let k := x % 8
  if k ≤ 5 then items (x >>> 3) k
  else (List.range 26).filter fun i => x.testBit (i+3)

def decode (r : Nat) : Row :=
  let n := r % 32
  let d := (r >>> 5) % 32
  let h := (r >>> 10) % 32
  let k := (r >>> 15) % 16
  let b := (r >>> 29) % 32
  ⟨b, n, d, h, (List.range k).map fun i => pool (r >>> (34+29*i))⟩

def rules (r : Nat) : List Rule :=
  let n := r % 32
  let k := (r >>> 15) % 16
  let w := (r >>> 19) % 1024
  (List.range w).map fun i =>
    let t := r >>> (34 + 29*k + (87+5*n)*i)
    let cs := items (t >>> 47) ((t >>> 43) % 16)
    ⟨t.testBit 1, t.testBit 0, pool (t >>> 2), (t >>> 31) % 4096, cs,
      (t >>> 87) % (2^(5*n))⟩

def Row.proved (s : Row) := Hard s.budget s.state

structure Stamp (r : Nat) : Prop where
  fact : (decode r).proved

structure Bundle (codes : List Nat) : Prop where
  fact : Proven (codes.map decode)

theorem empty : Bundle [] := ⟨by simp [Proven]⟩

theorem link {r : Nat} {codes : List Nat} (hs : Stamp r) (hp : Bundle codes) :
    Bundle (r :: codes) := by
  constructor
  intro s h
  rw [List.map_cons] at h
  rcases List.mem_cons.mp h with rfl | h
  · exact hs.fact
  · exact hp.fact s h

theorem useRow {head : Nat} (record l r : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : basic l r (codes.map decode) (rules record) (decode head) = true) :
    Stamp head := ⟨basic_sound hp.fact ok⟩

theorem ordinary {head : Nat}
    (none : (decode head).state.pools = [])
    (ok : numeric (decode head).state.n (decode head).state.d
      (decode head).budget (decode head).state.h = true) : Stamp head := by
  constructor
  unfold Row.proved Hard
  rw [none]
  exact numeric_sound ok

def single (s : Row) : Bool :=
  match s.state.pools with
  | [q] =>
    let m := (Lower.avoid (List.range s.state.n) q).length
    decide (1 ≤ s.state.d ∧ (m ≤ s.state.d ∨ pairLimit m s.state.d ≤ s.state.h)) &&
      numeric s.state.n s.state.d (s.budget+1) (s.state.h+1)
  | _ => false

theorem marked {head : Nat} (ok : single (decode head) = true) : Stamp head := by
  constructor
  unfold single at ok
  unfold Row.proved Hard
  split at ok
  · rename_i q eq
    rw [eq]
    obtain ⟨params, val⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hd, le⟩ := of_decide_eq_true params
    exact residual hd val le
  · contradiction

def direct (past : List Row) (s : Row) (r : Rule) : Bool :=
  !r.charged && !r.witness.positive &&
  r.check past s.budget s.state.h (List.range s.state.n) s.state.d s.state.pools

theorem direct_sound {past : List Row} {s : Row} {r : Rule} (hp : Proven past)
    (ok : direct past s r = true) : s.proved := by
  intro t
  obtain ⟨params, checks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hc, hn⟩ := Bool.and_eq_true_iff.mp params
  obtain ⟨cw, budget⟩ := Bool.and_eq_true_iff.mp checks
  have cost : r.charged = false := by simpa using hc
  have neg : r.witness.positive = false := by simpa using hn
  rw [cost] at budget
  apply restrict_witness hp (checkWitness_sound cw) budget
  unfold Witness.subproblem
  rw [neg, if_neg (by decide : ¬ (false = true))]
  apply weakenSolve _ (fun p h => ⟨p,h,List.Subset.refl p⟩) t
  exact fun _ ha => (List.mem_filter.mp ha).1

theorem reuse {head : Nat} (record : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : (rules record).any (direct (codes.map decode) (decode head)) = true) :
    Stamp head := by
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp ok
  exact ⟨direct_sound hp.fact hr⟩

end HHW.Budget.Eight
