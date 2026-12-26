import Synchronization

/-!
An example with 13 items. All nonedges of a complete tripartite
graph with an added pendant vertex are positive pools. The independent
restriction formed by its triangles and the pendant edge forces height
at least seven on the exact layer of eleven defectives.
-/

namespace HHW.ParityGraph
open Lower Synchronization
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private theorem partition_length {α : Type} (l : List α) (f : α → Bool) :
    l.length = (l.filter (fun x => !(f x))).length + (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases eq : f x <;> simp [eq] <;> omega

/-- Count a concrete family of distinct inputs routed into a decision tree. -/
theorem packing {h : Nat} {P : List Nat → Prop} (t : Tree h P)
    (l : List (List Nat)) (distinct : l.Pairwise (fun X Y => ¬ X.Perm Y))
    (ok : ∀ X ∈ l, P X) : l.length ≤ 2^h := by
  induction t generalizing l with
  | leaf one =>
    have small : l.length ≤ 1 := by
      match l with
      | [] => decide
      | [_] => exact Nat.le_refl _
      | X :: Y :: rest =>
        have ne := (List.pairwise_cons.mp distinct).1 Y List.mem_cons_self
        exact False.elim (ne (one X Y (ok _ List.mem_cons_self)
          (ok _ (List.Mem.tail _ List.mem_cons_self))))
    exact Nat.le_trans small (Nat.two_pow_pos _)
  | @ask h P q _ _ no yes =>
    let f := fun X : List Nat => X.any (fun a => a ∈ q)
    have eq (X) : f X = true ↔ Touch q X := by simp [f,List.any_eq_true,Touch]
    rw [partition_length l f,Nat.pow_succ,Nat.mul_two]
    apply Nat.add_le_add
    · apply no _ (List.Pairwise.filter _ distinct)
      intro X hx
      obtain ⟨mem,miss⟩ := List.mem_filter.mp hx
      refine ⟨ok X mem,?_⟩
      intro hit
      simp [(eq X).mpr hit] at miss
    · apply yes _ (List.Pairwise.filter _ distinct)
      intro X hx
      obtain ⟨mem,hit⟩ := List.mem_filter.mp hx
      exact ⟨ok X mem, (eq X).mp hit⟩

/-- The arguments of edge are ordered i < j. Item 12 is the pendant vertex. -/
def edge (i j : Nat) : Bool :=
  (j < 12 && i / 4 != j / 4) || (j == 12 && i == 0)

def nonedges : List (List Nat) :=
  (List.range 13).flatMap (fun j =>
    ((List.range j).filter (fun i => !(edge i j))).map (fun i => [i,j]))

/-- Input i locates one good item per part. The last input is the
    configuration where the two endpoints of the pendant edge are good. -/
def good (i : Nat) : List Nat :=
  if i < 64 then [i / 16, 4 + i / 4 % 4, 8 + i % 4] else [0,12]

def input (i : Nat) := (List.range 13).filter (fun x => x ∉ good i)

def chosen (X : List Nat) : Prop :=
  (X.length = 10 ∧ 12 ∈ X) ∨ (X.length = 11 ∧ 12 ∉ X)

theorem chosen_separated : Separated chosen := by
  intro X Y hx hy sub len
  rcases hx with ⟨x,ix⟩ | ⟨x,ix⟩ <;> rcases hy with ⟨y,iy⟩ | ⟨y,iy⟩
  · omega
  · exact iy (sub ix)
  · omega
  · omega

private def code : List Nat → Nat
  | [a,b,c] => 16*a + 4*(b-4) + (c-8)
  | _ => 64

private theorem recover : ∀ i ∈ List.range 65,
    code ((List.range 13).filter (fun x => x ∉ input i)) = i := by decide +kernel

private theorem valid : ∀ i ∈ List.range 65,
    ((input i).length = 10 ∧ 12 ∈ input i ∨ (input i).length = 11 ∧ 12 ∉ input i) ∧
    ∀ a ∈ good i, ∀ b ∈ good i, a < b → edge a b = true := by decide +kernel

private theorem meets_nonedges {i : Nat} (hi : i ∈ List.range 65) :
    Meets nonedges (input i) := by
  intro p hp
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ab,miss⟩ := List.mem_filter.mp ha
  have au := List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp ab) (List.mem_range.mp hb))
  by_cases xa : a ∈ good i
  · have xb : b ∉ good i := by
      intro hit
      have eq := (valid i hi).2 a xa b hit (List.mem_range.mp ab)
      simp [eq] at miss
    exact ⟨b,List.mem_filter.mpr ⟨hb,decide_eq_true xb⟩,by simp⟩
  · exact ⟨a,List.mem_filter.mpr ⟨au,decide_eq_true xa⟩,by simp⟩

theorem nonedges_count : nonedges.length = 29 := by decide +kernel

theorem lower {h : Nat} (t : Solve h (List.range 13) 11 nonedges) : 65 ≤ 2^h := by
  have joint := synchronize List.nodup_range (by decide : 11 < (List.range 13).length)
    (upward_meets nonedges) chosen_separated t
  have b : ((List.range 65).map input).length ≤ 2^h := by
    apply packing joint
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj ne per
      have eq : ((List.range 13).filter (fun x => x ∉ input i)) =
          ((List.range 13).filter (fun x => x ∉ input j)) := by
        apply List.filter_congr
        intro a _
        simp only [per.mem_iff]
      exact ne ((recover i hi).symm.trans ((congrArg code eq).trans (recover j hj)))
    · intro X hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      have choice := (valid i hi).1
      refine ⟨List.Pairwise.filter _ List.nodup_range,fun _ m => (List.mem_filter.mp m).1,
        ?_,?_,choice⟩
      · rcases choice with ⟨c,_⟩ | ⟨c,_⟩ <;> omega
      · exact meets_nonedges hi
  simpa using b

theorem no_six : ¬ Solve 6 (List.range 13) 11 nonedges :=
  fun t => (by decide : ¬ 65 ≤ 2^6) (lower t)

#print axioms no_six

/- Compute parity counts by separating the smallest unprocessed label.
   Once an unsatisfied positive pool lies wholly among processed labels,
   the corresponding branch is empty. -/

private def fast : List Nat → Nat → List (List Nat) → Nat
  | _, 0, R => if R.isEmpty then 1 else 0
  | [], k+1, R => if R.isEmpty && (k+1)%2 == 0 then 1 else 0
  | a :: U, k+1, R =>
    (if R.any (fun p => p.all (fun i => i ≤ a)) then 0 else fast U (k+1) R) +
    fast U k (R.filter (fun p => a ∉ p))

private theorem levels_step (d : Nat) : levels (d+2) = levels d ++ [d+2] := by
  have ne : (d+1)%2 ≠ d%2 := by omega
  unfold levels
  rw [List.range_succ, List.range_succ (n := d+1), Nat.add_mod_right]
  simp [List.filter_append,ne]

private theorem total_step (U : List Nat) (d : Nat) (R : List (List Nat)) :
    total U (levels (d+2)) R = total U (levels d) R + count U (d+2) R := by
  simp [total,levels_step]

private theorem total_zero (U : List Nat) (R : List (List Nat)) :
    total U (levels 0) R = if R.isEmpty then 1 else 0 := by
  rw [total,show levels 0 = [0] by decide]
  simp [List.isEmpty_iff]

private theorem total_one (U : List Nat) (R : List (List Nat)) :
    total U (levels 1) R = count U 1 R := by
  rw [total,show levels 1 = [1] by decide]
  simp

private theorem total_empty (d : Nat) (R : List (List Nat)) :
    total [] (levels d) R = if R.isEmpty && d%2 == 0 then 1 else 0 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp [total_zero]
    | 1 => simp [total_one]
    | k+2 =>
      rw [total_step,ih k (by omega),count_nil_succ,Nat.add_zero,Nat.add_mod_right]

private theorem total_cons (a : Nat) (U : List Nat) (d : Nat) (R : List (List Nat)) :
    total (a :: U) (levels (d+1)) R = total U (levels (d+1)) R +
      total U (levels d) (R.filter (fun p => a ∉ p)) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => simp [total_one,total_zero,count_step,List.isEmpty_iff]
    | 1 =>
      rw [total_step,total_step,total_zero,total_zero,total_one,count_step]
      have : count U (0+2) R = count U (1+1) R := rfl
      omega
    | k+2 =>
      rw [show k+2+1 = k+1+2 by omega,total_step,total_step,total_step,ih k (by omega),
        count_step]
      have : count U (k+1+2) R = count U (k+2+1) R := rfl
      omega

private theorem impossible {a : Nat} {U : List Nat} {R : List (List Nat)}
    (sorted : (a :: U).Pairwise (· < ·)) (bad : R.any (fun p => p.all (fun i => i ≤ a)))
    (D : List Nat) : total U D R = 0 := by
  obtain ⟨gt,ord⟩ := List.pairwise_cons.mp sorted
  have nd : U.Nodup := ord.imp (fun h => Nat.ne_of_lt h)
  obtain ⟨p,hp,full⟩ := List.any_eq_true.mp bad
  have zero (k : Nat) : count U k R = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨X,hx⟩ := count_pos nd pos
    obtain ⟨i,ix,ip⟩ := hx.2.2.2 p hp
    have le := of_decide_eq_true (List.all_eq_true.mp full i ip)
    exact (Nat.not_le_of_gt (gt _ (hx.2.1 ix))) le
  induction D with
  | nil => rfl
  | cons k D ih =>
    change count U k R + total U D R = 0
    rw [zero,ih]

private theorem fast_eq {U : List Nat} (sorted : U.Pairwise (· < ·))
    (k : Nat) (R : List (List Nat)) :
    fast U k R = total U (levels k) R := by
  induction U generalizing k R with
  | nil =>
    cases k with
    | zero => exact (total_zero [] R).symm
    | succ k => exact (total_empty (k+1) R).symm
  | cons a U ih =>
    cases k with
    | zero => exact (total_zero _ R).symm
    | succ k =>
      have ord := (List.pairwise_cons.mp sorted).2
      rw [fast,total_cons,ih ord k]
      split
      · rename_i hit
        rw [impossible sorted hit]
      · rw [ih ord]

theorem parity_counts :
    total (List.range 13) (levels 11) nonedges = 49 ∧
    total (List.range 13) (levels 10) nonedges = 64 := by
  rw [← fast_eq List.pairwise_lt_range,← fast_eq List.pairwise_lt_range]
  decide +kernel
#print axioms parity_counts


theorem strict_improvement :
    total (List.range 13) (levels 11) nonedges ≤ 2^6 ∧
    total (List.range 13) (levels 10) nonedges ≤ 2^6 ∧
    ¬ Solve 6 (List.range 13) 11 nonedges := by
  rw [parity_counts.1,parity_counts.2]
  exact ⟨by decide,by decide,no_six⟩

#print axioms strict_improvement

end HHW.ParityGraph
