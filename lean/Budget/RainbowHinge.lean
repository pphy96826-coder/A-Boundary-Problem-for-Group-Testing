import Budget.RainbowPanel
import Budget.RainbowCostBase
import Budget.RainbowOrdinaryBase
import Budget.RainbowCharge

/-! # One exceptional terminal class and the constraints on the earlier graph -/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (Independent degree neighbours total)
open Stability (incidences offset)

variable {n g d q ρ : Nat} {t : Frame n g} {M H : Labels} {R : Groups}

structure Hinge (t : Frame n g) (M : Labels) (R : Groups) : Prop where
  parts : t.B.Perm (M::R)
  active : ∀ H ∈ t.B, meet H t.Y ≠ []
  two : ∃ i ∈ meet M t.Y, ∃ j ∈ meet M t.Y, i ≠ j ∧ j ∉ neighbours i t.G
  center : Near.Support t.G (meet M t.Y) 2
  ordinary : ∀ H ∈ R, Near.Complete t.G (meet H t.Y)

namespace Hinge
variable (c : Hinge t M R)
include c

theorem mem : M ∈ t.B := c.parts.symm.subset (.head _)

theorem sub : R ⊆ t.B := fun _ h => c.parts.symm.subset (.tail _ h)

theorem out : M ∉ R := (List.nodup_cons.mp (c.parts.nodup t.late.data.nodup)).1

theorem count : R.length+2=g := by
  have := c.parts.length_eq
  rw [List.length_cons] at this
  have := t.lastColors
  omega

theorem clean : M.Nodup ∧ R.flatten.Nodup ∧ Avoid M R.flatten :=
  nodup_split ((show t.B.flatten.Perm (M++R.flatten) by
    simpa using c.parts.flatten).nodup t.terminal.2.1)

omit c in
theorem apart (t : Frame n g) : Near.Between t.G t.B :=
  fun _ h _ d ne _ u _ v e => t.late.apart _ h _ d ne _ u _ v (t.old _ _ e)

theorem ordinary_apart : Near.Between t.G R :=
  fun _ h _ d => apart t _ (c.sub h) _ (c.sub d)

theorem outside : Near.Separated t.G M R.flatten := by
  intro i im j jm e
  obtain ⟨H,h,jh⟩ := List.mem_flatten.mp jm
  exact apart t _ c.mem _ (c.sub h) (fun eq => c.out (eq.symm ▸ h)) _ im _ jh e

theorem combined : (meet M t.Y ++ meet R.flatten t.Y).Perm t.Cset := by
  have p := c.parts.symm.flatten.filter (fun v => decide (v ∈ t.Y))
  change (meet (M::R).flatten t.Y).Perm t.Cset at p
  rw [List.flatten_cons,meet_append] at p
  exact p

end Hinge

namespace Frame
variable (t : Frame n g)
def b := (priv (contacts t.G t.L) t.Y).length
def heavy := t.Y.filter (fun i => decide (2 < degree t.G t.L i))
def γ := t.heavy.length
def sizes (R : Groups) := R.map (u t.G t.Y t.Z)
def ε (R : Groups) := (R.map (eps t.G t.Y t.Z)).sum
def ordinaryMarks (R : Groups) := (R.map (mark t.G t.Y t.Z)).sum
def ordinaryDeficit (R : Groups) (q : Nat) :=
  ((t.sizes R).map (fun i => offset i q)).sum
def inside (M : Labels) := meet M t.Y
def uncovered (M : Labels) := (t.inside M).filter (fun i => decide (degree t.G t.Z i=0))
def centerCost (M : Labels) :=
  incidences t.G (t.inside M) (t.inside M)+2*incidences t.G (t.inside M) t.Z
end Frame

structure Input (t : Frame n g) (d q ρ : Nat) where
  T : Labels
  r : Nat
  hg : 4 ≤ g
  hq : 2 ≤ q
  hr : ρ ≤ 1
  special : q=2 → ρ=0
  ylen : t.Y.length=d-1
  rare : ρ=1 → t.Y.length=(g-1)*q
  width : ∀ H ∈ t.B, H.length≤q+1
  isolated : Isolated n g t.G t.L t.Y T
  deletion : T.length ≤ r
  budget : Budget (IndependentSets t.G n t.L.length) r
  cap : total t.Y (degree t.G t.Y)+g*(q*(q+1))+2*t.γ+2*(r-t.b)+2 ≤
    2*t.Y.length*q+2*(U q+ρ)

def Central (t : Frame n g) (M : Labels) (w : Nat) : Prop :=
  w ≤ 2 ∧ Near.Support t.G (t.uncovered M) (2-w) ∧
  ∃ W : Labels, W.Nodup ∧ W ⊆ t.uncovered M ∧ Independent t.G W ∧ W.length+w=2

end HHW.ExactPairs.Rainbow.Terminal
