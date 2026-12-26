import Budget.PairClose
import Budget.PairCross

/-!
# The grouping bound for tests of exactly two items

Use an ordered partition with at least three nonempty groups. Tests
inside each group are made row by row. A first negative permits folding
the completed groups and using the pair bound. When every group is
positive, two groups are located by cross-tests and supply padding.

The input to `grouped_sizes` is a list of group sizes minus one, with
the first two entries and the last entry supplied separately. No sorting
hypothesis is needed.
-/

namespace HHW.ExactPairs.Group

variable {U A B Z : List Nat} {R S : List (List Nat)} {n d h : Nat}

/-- Cost in excess of one test per nonrepresentative label. -/
def fees (R : List (List Nat)) : Nat := mass (R.map (fun A => A.length-1))

def spent (R : List (List Nat)) : Nat := extras R + fees R

theorem fees_append (R S : List (List Nat)) : fees (R ++ S) = fees R + fees S := by
  simp [fees,mass,List.sum_append]

theorem fees_cons (A : List Nat) (R : List (List Nat)) :
    fees (A :: R) = tri (A.length-1)+fees R := by
  simp [fees,mass]

private theorem spent_part (f : Fits U (R ++ A :: S)) :
    spent (R ++ A :: S) = spent R + tri A.length + spent S := by
  unfold spent
  rw [extras_append f,extras_cons f.right,fees_append,fees_cons,tri_step A.length]
  omega

private theorem spent_one (f : Fits U (R ++ [A])) :
    spent (R ++ [A]) = spent R + tri A.length := by
  rw [spent_part f]
  rfl

private theorem advance (f : Fits (List.range n) (R ++ A :: S))
    (count : extras (R ++ A :: S) = d)
    (pay : spent (R ++ A :: S) ≤ h)
    (room : (n+3*d)/2-1+fees R+tri (A.length-2) ≤ h)
    (next : Tree n (h-spent (R ++ [A])) (Ready n d (R ++ [A]))) :
    Tree n (h-spent R) (Ready n d R) := by
  have split := spent_part f
  have f' : Fits (List.range n) (R ++ [A]) := by
    have t : Fits (List.range n) ((R ++ [A]) ++ S) := by
      simpa [List.append_assoc] using f
    exact t.left
  apply internal f.right.head f.right.head_sub (by omega)
  · rw [spent_one f',← Nat.sub_sub] at next
    apply next.mono
    rintro X ⟨⟨valid,done⟩,full⟩
    refine ⟨valid,?_⟩
    intro B bm
    rcases List.mem_append.mp bm with prior | last
    · exact done B prior
    · exact (List.mem_singleton.mp last).symm ▸ full
  · intro x y W t found charge
    apply close f count found _ charge
    unfold spent at *
    omega

private theorem scan (f : Fits (List.range n) (R ++ (S ++ [Z])))
    (count : extras (R ++ (S ++ [Z])) = d)
    (pay : spent (R ++ (S ++ [Z])) ≤ h)
    (room : (n+3*d)/2-1 + fees R + fees S + tri (Z.length-2) ≤ h)
    (last : Tree n (h-spent (R ++ (S ++ [Z]))) (Ready n d (R ++ (S ++ [Z])))) :
    Tree n (h-spent R) (Ready n d R) := by
  induction S generalizing R with
  | nil =>
    have zero : fees [] = 0 := rfl
    rw [zero,Nat.add_zero] at room
    exact advance f count pay room last
  | cons A S ih =>
    rw [fees_cons] at room
    have charge := tri_step (A.length-1)
    rw [show A.length-1-1 = A.length-2 by omega] at charge
    refine advance f count pay (by omega) ?_
    apply ih (R := R ++ [A])
    · simpa [List.append_assoc] using f
    · simpa [List.append_assoc] using count
    · simpa [List.append_assoc] using pay
    · rw [fees_append, fees_cons,show fees [] = 0 by rfl]
      omega
    · simpa [List.append_assoc] using last

private theorem prod (ha : 1 ≤ A.length) (hb : 1 ≤ B.length) :
    A.length * B.length = (A.length-1)*(B.length-1)+(A.length-1)+(B.length-1)+1 := by
  generalize A.length = a at *
  generalize B.length = b at *
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [Nat.succ_mul,Nat.mul_succ,Nat.add_sub_cancel,Nat.add_sub_cancel]
      omega

/-- A general ordered use of the grouping algorithm. A and B are the
two groups used for the cross-tests. Z is the last group searched. -/
theorem grouped (f : Fits (List.range n) (A :: B :: (R ++ [Z])))
    (all : (A :: B :: (R ++ [Z])).flatten = List.range n)
    (count : extras (A :: B :: (R ++ [Z])) = d) :
    Solvable n d (max ((n+3*d)/2-1+fees (A :: B :: R)+tri (Z.length-2))
      (2*d+fees (A :: B :: R)+tri (Z.length-1)+(A.length-1)*(B.length-1))) := by
  let h := max ((n+3*d)/2-1+fees (A :: B :: R)+tri (Z.length-2))
      (2*d+fees (A :: B :: R)+tri (Z.length-1)+(A.length-1)*(B.length-1))
  let C := A :: B :: (R ++ [Z])
  have bill : spent C + (A.length*B.length-1+extras (R ++ [Z])) ≤ h := by
    have fa := f.size _ List.mem_cons_self
    have fb := f.tail.size _ List.mem_cons_self
    have due := count
    rw [extras_cons f,extras_cons f.tail] at due
    have fee : fees C = fees (A :: B :: R)+tri (Z.length-1) := by
      rw [show C = (A :: B :: R) ++ [Z] by rfl,fees_append,fees_cons]
      rfl
    rw [spent,fee,prod fa fb,show extras C = d from count]
    omega
  have endgame : Tree n (h-spent C) (Ready n d C) :=
    (cross f all count (P := Ready n d C) (fun _ hx => hx)).lift (by omega)
  have t : Tree n (h-spent []) (Ready n d []) :=
    scan (R := []) (S := A :: B :: R) (Z := Z) f count
      (by change spent C ≤ h; omega) (by rw [show fees [] = 0 by rfl]; omega) endgame
  exact t.mono (fun _ hx => ⟨hx,by simp [Done]⟩)

/-- Realize group sizes by consecutive segments of a given list. -/
private theorem realize (xs U : List Nat) (size : U.length = xs.sum+xs.length) :
    ∃ R : List (List Nat), R.flatten = U ∧ (∀ A ∈ R, 1 ≤ A.length) ∧
      R.map (fun A => A.length-1) = xs := by
  induction xs generalizing U with
  | nil =>
    simp at size
    exact ⟨[],by simp [size],by simp,by simp⟩
  | cons a xs ih =>
    rw [List.sum_cons,List.length_cons] at size
    obtain ⟨R,eq,non,values⟩ := ih (U.drop (a+1)) (by rw [List.length_drop]; omega)
    have width : (U.take (a+1)).length = a+1 := by rw [List.length_take]; omega
    refine ⟨U.take (a+1)::R,?_,?_,?_⟩
    · rw [List.flatten_cons,eq,List.take_append_drop]
    · intro B m
      rcases List.mem_cons.mp m with rfl | hb
      · omega
      · exact non B hb
    · rw [List.map_cons,width,values,Nat.add_sub_cancel]

/-- The entries a, b, xs, z are the ordered group sizes minus one. -/
theorem grouped_sizes {a b z : Nat} {xs : List Nat}
    (count : a+b+xs.sum+z=d) (size : n=d+xs.length+3) :
    Solvable n d (max ((n+3*d)/2-1+tri a+tri b+mass xs+tri (z-1))
      (2*d+tri a+tri b+mass xs+tri z+a*b)) := by
  obtain ⟨C,all,non,values⟩ := realize (a :: b :: (xs ++ [z])) (List.range n) (by
    simp only [List.length_range,List.sum_cons,List.length_cons,List.sum_append,
      List.length_append,List.length_nil,List.sum_nil]
    omega)
  have f : Fits (List.range n) C :=
    ⟨List.nodup_range,by rw [all]; exact List.nodup_range,all ▸ List.Subset.refl _,non⟩
  have len := congrArg List.length values
  simp only [List.length_map,List.length_cons,List.length_append,List.length_nil] at len
  have total : extras C = d := by
    rw [extras,all,List.length_range]
    omega
  obtain ⟨A,T,rfl,ma,tail⟩ := List.map_eq_cons_iff.mp values
  obtain ⟨B,T',rfl,mb,body⟩ := List.map_eq_cons_iff.mp tail
  obtain ⟨R,K,rfl,mr,last⟩ := List.map_eq_append_iff.mp body
  obtain ⟨Z,rfl,mz⟩ := List.map_eq_singleton_iff.mp last
  have t := grouped f all total
  have price : fees (A :: B :: R) = tri a + tri b + mass xs := by
    rw [fees_cons,fees_cons,ma,mb,fees,mr,Nat.add_assoc]
  rw [price,ma,mb,mz,show Z.length-2 = z-1 by omega] at t
  exact t.lift (by omega)

#print axioms grouped_sizes

end HHW.ExactPairs.Group
