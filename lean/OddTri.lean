import Clique.Compression
import Scale40.Packed

/-! A short certificate for an isolated positive triangle. Each expansion
    replaces a free item by three items, of which at most one is good. -/

namespace HHW.Scale.Triangle
open HHW.Lower

private def edges (a b c : Nat) : List (List Nat) := [[a,b],[a,c],[b,c]]

private theorem hit_edges {a b c : Nat} {Y p : List Nat}
    (one : Clique.OneGood [a,b,c] Y) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hp : p ∈ edges a b c) : Touch p Y := by
  have hit : ∀ i ∈ [a,b,c], ∀ j ∈ [a,b,c], i ≠ j → Touch [i,j] Y := by
    intro i hi j hj ne
    rcases one i hi j hj ne with t|t
    · exact ⟨i,t,by simp⟩
    · exact ⟨j,t,by simp⟩
  simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact hit _ (by simp) _ (by simp) ab
  · exact hit _ (by simp) _ (by simp) ac
  · exact hit _ (by simp) _ (by simp) bc

def check (code : Nat) (c p : Claim) : Bool :=
  let a := p.n-1
  let C := [a,a+1,a+2]
  let V := List.range a
  decide (c.d = p.d+2 ∧ c.h = p.h+2 ∧ p.n = a+1 ∧ ∀ q ∈ p.pools, q ⊆ V) &&
  renameOK (fun i => (code >>> (6*i)) % 64) (List.range c.n) c.pools (C ++ V)
    (edges a (a+1) (a+2) ++ p.pools)

theorem sound {code : Nat} {c p : Claim}
    (prev : p.Hard) (ok : check code c p = true) : c.Hard := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨de,he,pe,sub⟩,ren⟩ := ok
  let a := p.n-1
  let C := [a,a+1,a+2]
  let V := List.range a
  have nd : (C ++ V).Nodup := by
    simp [C,V,List.nodup_cons,List.mem_range,List.nodup_range]
  have av : a ∉ V := by simp [V]
  intro t
  have big := renameOK_sound ren t
  rw [de,he] at big
  apply prev
  have small : Solve p.h (a :: V) p.d p.pools := by
    apply (Clique.pools_iff (d := p.d) (h := p.h) nd av (by simp [C]) sub).mp
    apply Tree.mono big
    rintro Y ⟨val,one⟩
    refine ⟨val.1,val.2.1,val.2.2.1,?_⟩
    intro q hq
    rcases List.mem_append.mp hq with edge | pool
    · exact hit_edges one (by omega) (by omega) (by omega) edge
    · exact val.2.2.2 q pool
  refine weakenSolve ?_ (fun q h => ⟨q,h,List.Subset.refl _⟩) small
  intro i hi
  simp only [List.mem_cons,V,List.mem_range]
  have := List.mem_range.mp hi
  omega

theorem byTriangle {h z : Nat} (code : Nat) (prev : Stamp z)
    (ok : check code (decode h).claim (decode z).claim = true) : Stamp h :=
  ⟨sound prev.fact ok⟩

#print axioms byTriangle

end HHW.Scale.Triangle
