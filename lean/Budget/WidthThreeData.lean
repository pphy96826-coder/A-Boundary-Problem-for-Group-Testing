import Budget.WidthThreeChecker
import Budget.EightData

namespace HHW.Budget.WidthThree.Engine
open Lower (Claim Witness)
open Lower.Kernel
open Eight (Row Rule decode rules direct single numeric)
variable {W : Nat}

/-- Reuse the budget encoding at any specified width. -/
def proved (W : Nat) (s : Row) := Hard W s.budget s.state

structure Stamp (W : Nat) (r : Nat) : Prop where
  fact : proved W (decode r)

structure Bundle (W : Nat) (codes : List Nat) : Prop where
  fact : Proven W (codes.map decode)

theorem empty : Bundle W [] := ⟨by simp [Proven]⟩

theorem link {r : Nat} {codes : List Nat} (hs : Stamp W r) (hp : Bundle W codes) :
    Bundle W (r :: codes) := by
  constructor
  intro s h
  rw [List.map_cons] at h
  rcases List.mem_cons.mp h with rfl | h
  · exact hs.fact
  · exact hp.fact s h

theorem useRow {head : Nat} (record l r : Nat) {codes : List Nat} (hp : Bundle W codes)
    (ok : basic W l r (codes.map decode) (rules record) (decode head) = true) :
    Stamp W head := ⟨basic_sound hp.fact ok⟩

theorem ordinary {head : Nat}
    (none : (decode head).state.pools = [])
    (ok : numeric (decode head).state.n (decode head).state.d
      (decode head).budget (decode head).state.h = true) : Stamp W head :=
  ⟨fun t => (Eight.ordinary (head := head) none ok).fact (CappedTree.forget t)⟩

theorem marked {head : Nat} (ok : single (decode head) = true) : Stamp W head :=
  ⟨fun t => (Eight.marked (head := head) ok).fact (CappedTree.forget t)⟩

theorem direct_sound {past : List Row} {s : Row} {r : Rule} (hp : Proven W past)
    (ok : direct past s r = true) : proved W s := by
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

theorem reuse {head : Nat} (record : Nat) {codes : List Nat} (hp : Bundle W codes)
    (ok : (rules record).any (direct (codes.map decode) (decode head)) = true) :
    Stamp W head := by
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp ok
  exact ⟨direct_sound hp.fact hr⟩

end HHW.Budget.WidthThree.Engine
