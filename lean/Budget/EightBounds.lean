import Budget.EightWitness
import Budget.Lower
import Budget.Upper
import Boundary.Kernel
import BoundaryRule

namespace HHW.Budget.Eight
open Lower (Valid Touch avoid)
open Lower.Kernel
variable {n d h b : Nat} {q U X : List Nat}

/-- The unrestricted diagonal supplies lower bounds at every budget. -/
private theorem diagonal (hd : 1 ≤ d) (le : d ≤ 8) :
    IndividualOptimal (3*d) d :=
  (HHW.individual_iff (by omega)).mpr (Boundary.Kernel.first_eight d hd le)

theorem zone (b : Nat) : Zone b 8 0 := by
  intro n d hd le dn nn s
  have top := HHW.individual_initial dn (by omega) (diagonal hd le)
  exact ((HHW.individual_iff (by omega)).mp top) s.forget

def pairLimit (n d : Nat) := min (n-1) ((n+3*d)/2-1)

def numeric (n d b h : Nat) : Bool :=
  decide (1 ≤ d ∧ d < n ∧ d ≤ 8 ∧ n ≤ 27 ∧
    (h < min (n-1) (3*d-1) ∨
      (d ≤ 7 ∧ 3*d+2 ≤ n ∧ h < 3*d) ∨
      (b < d ∧ h < pairLimit n d) ∨
      2^h < choose (table d) n))

theorem numeric_sound (ok : numeric n d b h = true) : ¬ Solvable b n d h := by
  intro t
  obtain ⟨hd, dn, le, hn, cases⟩ := of_decide_eq_true ok
  rcases cases with short | edge | extra | cap
  · by_cases below : n ≤ 3*d
    · exact (HHW.individual_initial dn below (diagonal hd le)).2 _ (by omega) t.forget
    · exact (diagonal hd le).2 _ (by omega) (HHW.down_n_le (by omega) t.forget)
  · obtain ⟨hi, large, width⟩ := edge
    have optimal : IndividualOptimal (3*d+2+1) (d+1) := by
      rw [show 3*d+2+1 = 3*(d+1) by omega]
      exact diagonal (by omega) (by omega)
    have deny := (HHW.individual_pair_iff (n := 3*d+2) (d := d) (by omega) (by omega)).mp optimal
    exact deny ((HHW.down_n_le large t.forget).weaken_height (by omega))
  · obtain ⟨bd, short⟩ := extra
    exact Nat.not_le_of_gt short (Zone.lower (zone b) (Nat.le_refl _) (by omega) bd dn t)
  · rw [choose_eq (by omega) hn] at cap
    have bound := Lower.count_le List.nodup_range (Tree.forget t)
    change Lower.binom (List.range n).length d ≤ 2^h at bound
    rw [List.length_range] at bound
    exact Nat.not_le_of_gt cap bound

private theorem fills (v : Valid U d [] X) (small : U.length ≤ d) : U ⊆ X := by
  intro i hi
  apply Classical.byContradiction
  intro miss
  have nd : (i :: X).Nodup := List.nodup_cons.mpr ⟨miss, v.1⟩
  have le := nd.length_le_of_subset (List.cons_subset.mpr ⟨hi,v.2.1⟩)
  rw [List.length_cons,v.2.2.1] at le
  omega

theorem cheap_negative (nd : U.Nodup) (hd : 1 ≤ d)
    (le : U.length ≤ d ∨ pairLimit U.length d ≤ h) : Solve b h U d [] := by
  by_cases dn : d < U.length
  · apply (Equal.full_iff nd).mpr
    apply ((Budget.last_one b).upper (by decide) hd dn).lift
    exact le.resolve_left (by omega)
  · apply Tree.leaf
    intro X Y hx hy
    apply (List.perm_ext_iff_of_nodup hx.1 hy.1).mpr
    exact fun _ => ⟨fun i => fills hy (by omega) (hx.2.1 i),
      fun i => fills hx (by omega) (hy.2.1 i)⟩

/-- Prepend the marked pool as a charged test. A cheap negative
    continuation then certifies a lower bound on the positive input family. -/
theorem residual (hd : 1 ≤ d)
    (ok : numeric n d (b+1) (h+1) = true)
    (le : (avoid (List.range n) q).length ≤ d ∨ pairLimit (avoid (List.range n) q).length d ≤ h) :
    ¬ Solve b h (List.range n) d [q] := by
  intro t
  apply numeric_sound ok
  refine Tree.ask (c := b) q (by omega) (Or.inr (by omega)) ?_ ?_
  · apply Tree.mono (cheap_negative (List.Pairwise.filter _ List.nodup_range) hd le)
    rintro X ⟨hx, miss⟩
    exact ⟨hx.1, fun i hi => List.mem_filter.mpr
      ⟨hx.2.1 hi, decide_eq_true (fun iq => miss ⟨i,hi,iq⟩)⟩, hx.2.2⟩
  · apply Tree.mono t
    rintro X ⟨hx, hit⟩
    exact ⟨hx.1, hx.2.1, hx.2.2.1, List.forall_mem_cons.mpr ⟨hit,hx.2.2.2⟩⟩

end HHW.Budget.Eight
