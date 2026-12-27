import Budget.TwoTwo

/-!
# Three defectives with three large tests: explicit upper bounds

We verify five decision trees on all unordered triples. The strategy
checker is the same as in Budget.TwoTwo. Its soundness is independent
of how the candidate family is enumerated.
-/

namespace HHW.Budget.Equal.Three

open Lower (Touch Valid)
open TwoTwo TwoTwo.Plan

variable {n h b : Nat} {P : List Nat → Prop} {X : List Nat}

private theorem change_order (t : Tree b h P) :
    Tree b h (fun X => ∃ Y, X.Perm Y ∧ P Y) := by
  induction t with
  | leaf one =>
    apply Tree.leaf
    rintro X Y ⟨A,xa,a⟩ ⟨B,yb,b⟩
    exact xa.trans ((one A B a b).trans yb.symm)
  | ask q cost small _ _ no yes =>
    refine .ask q cost small (no.mono ?_) (yes.mono ?_)
    · rintro X ⟨⟨Y,e,p⟩,miss⟩
      exact ⟨Y,e,p,fun ⟨i,iY,iq⟩ => miss ⟨i,e.mem_iff.mpr iY,iq⟩⟩
    · rintro X ⟨⟨Y,e,p⟩,i,ix,iq⟩
      exact ⟨Y,e,p,i,e.mem_iff.mp ix,iq⟩

def triples (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun i =>
    (List.range i).flatMap fun j =>
      (List.range j).map fun k => [i,j,k]

private theorem triple {i j k : Nat} (hi : i < n) (hj : j < i) (hk : k < j) :
    [i,j,k] ∈ triples n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr hj,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩⟩

private theorem represent (hx : Valid (List.range n) 3 [] X) :
    ∃ Y, X.Perm Y ∧ Y ∈ triples n := by
  obtain ⟨nd,sub,len,_⟩ := hx
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, X = [i,j,k] := by
    match X with
    | [] => simp at len
    | [_] => simp at len
    | [_,_] => simp at len
    | i::j::k::xs =>
      have z : xs.length = 0 := by simp only [List.length_cons] at len; omega
      exact ⟨i,j,k,by rw [List.length_eq_zero_iff.mp z]⟩
  have hi := List.mem_range.mp (sub (by simp : i ∈ [i,j,k]))
  have hj := List.mem_range.mp (sub (by simp : j ∈ [i,j,k]))
  have hk := List.mem_range.mp (sub (by simp : k ∈ [i,j,k]))
  have sep : (i ≠ j ∧ i ≠ k) ∧ j ≠ k := by simpa using nd
  have swap (a b c : Nat) : [a,b,c].Perm [b,a,c] := List.Perm.swap ..
  have last (a b c : Nat) : [a,b,c].Perm [a,c,b] := .cons _ (.swap ..)
  by_cases a : i < j
  · by_cases z : j < k
    · exact ⟨[k,j,i],((swap i j k).trans (last j i k)).trans (swap j k i),triple hk z a⟩
    by_cases y : i < k
    · exact ⟨[j,k,i],(swap i j k).trans (last j i k),triple hj (by omega) y⟩
    exact ⟨[j,i,k],swap i j k,triple hj (by omega) (by omega)⟩
  by_cases z : i < k
  · exact ⟨[k,i,j],(last i j k).trans (swap i k j),triple hk z (by omega)⟩
  by_cases y : j < k
  · exact ⟨[i,k,j],last i j k,triple hi (by omega) y⟩
  exact ⟨[i,j,k],.refl _,triple hi (by omega) (by omega)⟩

private theorem certify {t : Plan} (ok : check t 3 h (triples n)) : Solvable 3 n 3 h :=
  (change_order (check_sound ok)).mono (fun _ hx => represent hx)

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

private def tree13 : Plan :=
  (step [0, 1, 2]
    (step [3, 4]
      (step [5]
        (step [6]
          (step [7]
            (step [8]
              (step [9] leaf (step [10] leaf (step [11] leaf leaf)))
              (step [9]
                (step [10] leaf (step [11] leaf leaf))
                (step [10] (step [11] leaf leaf) leaf)))
            (step [8]
              (step [9]
                (step [10] leaf (step [11] leaf leaf))
                (step [10] (step [11] leaf leaf) leaf))
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf)))
          (step [7]
            (step [8]
              (step [9]
                (step [10] leaf (step [11] leaf leaf))
                (step [10] (step [11] leaf leaf) leaf))
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf))
            (step [8]
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf)
              leaf)))
        (step [6]
          (step [7]
            (step [8]
              (step [9]
                (step [10] leaf (step [11] leaf leaf))
                (step [10] (step [11] leaf leaf) leaf))
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf))
            (step [8]
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf)
              leaf))
          (step [7]
            (step [8]
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf)
              leaf)
            leaf)))
      (step [3]
        (step [3, 5]
          (step [6, 7]
            (step [8]
              (step [9]
                (step [10] leaf (step [11] leaf leaf))
                (step [10] (step [11] leaf leaf) leaf))
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf))
            (step [6]
              (step [6, 8]
                (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
                leaf)
              (step [7, 8]
                (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
                (step [7] leaf leaf))))
          (step [3, 6]
            (step [7, 8]
              (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
              (step [7] leaf leaf))
            leaf))
        (step [4, 5]
          (step [6, 7]
            (step [8]
              (step [9]
                (step [10] leaf (step [11] leaf leaf))
                (step [10] (step [11] leaf leaf) leaf))
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf))
            (step [6]
              (step [6, 8]
                (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
                leaf)
              (step [7, 8]
                (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
                (step [7] leaf leaf))))
          (step [4]
            (step [4, 6]
              (step [7, 8]
                (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
                (step [7] leaf leaf))
              leaf)
            (step [5, 6]
              (step [7, 8]
                (step [9, 10] (step [11] leaf leaf) (step [9] leaf leaf))
                (step [7] leaf leaf))
              (step [5] leaf leaf))))))
    (step [3, 4, 5]
      (step [6, 7, 8]
        (step [0]
          (step [1]
            (step [9]
              (step [10] leaf (step [11] leaf leaf))
              (step [10] (step [11] leaf leaf) leaf))
            (step [2]
              (step [9]
                (step [10] leaf (step [11] leaf leaf))
                (step [10] (step [11] leaf leaf) leaf))
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf)))
          (step [1]
            (step [2]
              (step [9]
                (step [10] leaf (step [11] leaf leaf))
                (step [10] (step [11] leaf leaf) leaf))
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf))
            (step [2]
              (step [9] (step [10] (step [11] leaf leaf) leaf) leaf)
              leaf)))
        (step [6, 9]
          (step [7]
            (step [0, 7]
              (step [1]
                (step [1, 10] (step [11] leaf leaf) leaf)
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf)))
              (step [7, 1]
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf))
                leaf))
            (step [0, 8]
              (step [1]
                (step [1, 10] (step [11] leaf leaf) leaf)
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf)))
              (step [8, 1]
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf))
                (step [0] (step [1] leaf leaf) (step [8] leaf leaf)))))
          (step [9, 7]
            (step [0, 8]
              (step [1]
                (step [1, 10] (step [11] leaf leaf) leaf)
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf)))
              (step [8, 1]
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf))
                (step [0] (step [1] leaf leaf) (step [8] leaf leaf))))
            (step [6]
              (step [7]
                (step [0, 1] leaf (step [0] leaf leaf))
                (step [0, 1] leaf (step [0] leaf leaf)))
              (step [9]
                (step [0, 1] leaf (step [0] leaf leaf))
                (step [0, 1] leaf (step [0] leaf leaf)))))))
      (step [6, 7, 8, 9]
        (step [3]
          (step [4]
            (step [0, 4]
              (step [1]
                (step [1, 10] (step [11] leaf leaf) leaf)
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf)))
              (step [4, 1]
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf))
                leaf))
            (step [0, 5]
              (step [1]
                (step [1, 10] (step [11] leaf leaf) leaf)
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf)))
              (step [5, 1]
                (step [2, 10] (step [11] leaf leaf) (step [2] leaf leaf))
                (step [0] (step [1] leaf leaf) (step [5] leaf leaf)))))
          (step [0]
            (step [1]
              (step [1, 4]
                (step [5, 10] (step [11] leaf leaf) (step [5] leaf leaf))
                leaf)
              (step [2, 4]
                (step [5, 10] (step [11] leaf leaf) (step [5] leaf leaf))
                (step [2] leaf leaf)))
            (step [1, 2]
              (step [4, 5]
                (step [10, 11] leaf (step [10] leaf leaf))
                (step [4] leaf leaf))
              (step [1] leaf leaf))))
        (step [6, 7]
          (step [8]
            (step [3, 4]
              (step [0, 1] leaf (step [0] leaf leaf))
              (step [3]
                (step [0, 1] leaf (step [0] leaf leaf))
                (step [0, 1] leaf (step [0] leaf leaf))))
            (step [3, 4]
              (step [0, 1] leaf (step [0] leaf leaf))
              (step [3]
                (step [0, 1] leaf (step [0] leaf leaf))
                (step [0, 1] leaf (step [0] leaf leaf)))))
          (step [6]
            (step [3, 4]
              (step [0, 1] leaf (step [0] leaf leaf))
              (step [3]
                (step [0, 1] leaf (step [0] leaf leaf))
                (step [0, 1] leaf (step [0] leaf leaf))))
            (step [3, 4]
              (step [0, 1] leaf (step [0] leaf leaf))
              (step [3]
                (step [0, 1] leaf (step [0] leaf leaf))
                (step [0, 1] leaf (step [0] leaf leaf)))))))))

theorem upper13 : Solvable 3 13 3 9 :=
  certify (t := tree13) (by decide +kernel)

#print axioms upper13

private def tree16 : Plan :=
  (step [0, 1, 2, 3]
    (step [4, 5]
      (step [6, 7]
        (step [8]
          (step [9]
            (step [10]
              (step [11]
                (step [12] leaf (step [13] leaf (step [14] leaf leaf)))
                (step [12]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf)))
              (step [11]
                (step [12]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf))
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf)))
            (step [10]
              (step [11]
                (step [12]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf))
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf))
              (step [11]
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf)
                leaf)))
          (step [9]
            (step [10]
              (step [11]
                (step [12]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf))
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf))
              (step [11]
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf)
                leaf))
            (step [10]
              (step [11]
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf)
                leaf)
              leaf)))
        (step [6]
          (step [6, 8]
            (step [9, 10]
              (step [11]
                (step [12]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf))
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf))
              (step [9]
                (step [9, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  leaf)
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))))
            (step [6, 9]
              (step [10, 11]
                (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                (step [10] leaf leaf))
              leaf))
          (step [7, 8]
            (step [9, 10]
              (step [11]
                (step [12]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf))
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf))
              (step [9]
                (step [9, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  leaf)
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))))
            (step [7]
              (step [7, 9]
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))
                leaf)
              (step [8, 9]
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [8] leaf leaf))))))
      (step [4]
        (step [4, 6]
          (step [7, 8]
            (step [9, 10]
              (step [11]
                (step [12]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf))
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf))
              (step [9]
                (step [9, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  leaf)
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))))
            (step [7]
              (step [7, 9]
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))
                leaf)
              (step [8, 9]
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [8] leaf leaf))))
          (step [4, 7]
            (step [8, 9]
              (step [10, 11]
                (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                (step [10] leaf leaf))
              (step [8] leaf leaf))
            leaf))
        (step [5, 6]
          (step [7, 8]
            (step [9, 10]
              (step [11]
                (step [12]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf))
                (step [12] (step [13] (step [14] leaf leaf) leaf) leaf))
              (step [9]
                (step [9, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  leaf)
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))))
            (step [7]
              (step [7, 9]
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))
                leaf)
              (step [8, 9]
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [8] leaf leaf))))
          (step [5]
            (step [5, 7]
              (step [8, 9]
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [8] leaf leaf))
              leaf)
            (step [6, 7]
              (step [8, 9]
                (step [10, 11]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [8] leaf leaf))
              (step [6] leaf leaf))))))
    (step [4, 5, 6, 7]
      (step [8, 9, 10]
        (step [11, 12]
          (step [0]
            (step [1]
              (step [2]
                (step [13] leaf (step [14] leaf leaf))
                (step [3]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf)))
              (step [2]
                (step [3]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf))
                (step [3] (step [13] (step [14] leaf leaf) leaf) leaf)))
            (step [1]
              (step [2]
                (step [3]
                  (step [13] leaf (step [14] leaf leaf))
                  (step [13] (step [14] leaf leaf) leaf))
                (step [3] (step [13] (step [14] leaf leaf) leaf) leaf))
              (step [2]
                (step [3] (step [13] (step [14] leaf leaf) leaf) leaf)
                leaf)))
          (step [11]
            (step [11, 13]
              (step [14, 15]
                (step [0]
                  (step [1] leaf (step [2] leaf leaf))
                  (step [1, 2] leaf (step [1] leaf leaf)))
                (step [14]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))
              (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
            (step [12, 13]
              (step [14, 15]
                (step [0]
                  (step [1] leaf (step [2] leaf leaf))
                  (step [1, 2] leaf (step [1] leaf leaf)))
                (step [14]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))
              (step [12]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))))
        (step [8, 11]
          (step [9]
            (step [0, 9]
              (step [1, 12]
                (step [2]
                  (step [2, 13] (step [14] leaf leaf) leaf)
                  (step [3, 13] (step [14] leaf leaf) (step [3] leaf leaf)))
                (step [12, 2]
                  (step [3, 13] (step [14] leaf leaf) (step [3] leaf leaf))
                  (step [1] (step [2] leaf leaf) (step [12] leaf leaf))))
              (step [9, 1]
                (step [2, 3]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [2] leaf leaf))
                leaf))
            (step [0, 10]
              (step [1, 12]
                (step [2]
                  (step [2, 13] (step [14] leaf leaf) leaf)
                  (step [3, 13] (step [14] leaf leaf) (step [3] leaf leaf)))
                (step [12, 2]
                  (step [3, 13] (step [14] leaf leaf) (step [3] leaf leaf))
                  (step [1] (step [2] leaf leaf) (step [12] leaf leaf))))
              (step [10, 1]
                (step [2, 3]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [2] leaf leaf))
                (step [0]
                  (step [1, 2] leaf (step [1] leaf leaf))
                  (step [10] leaf leaf)))))
          (step [11, 9]
            (step [0, 10]
              (step [1, 12]
                (step [2]
                  (step [2, 13] (step [14] leaf leaf) leaf)
                  (step [3, 13] (step [14] leaf leaf) (step [3] leaf leaf)))
                (step [12, 2]
                  (step [3, 13] (step [14] leaf leaf) (step [3] leaf leaf))
                  (step [1] (step [2] leaf leaf) (step [12] leaf leaf))))
              (step [10, 1]
                (step [2, 3]
                  (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                  (step [2] leaf leaf))
                (step [0]
                  (step [1, 2] leaf (step [1] leaf leaf))
                  (step [10] leaf leaf))))
            (step [8]
              (step [9]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
              (step [11]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))))))
      (step [8, 9, 10, 11, 12]
        (step [4, 13]
          (step [5, 14]
            (step [6]
              (step [6, 15]
                (step [0]
                  (step [1] leaf (step [2] leaf leaf))
                  (step [1, 2] leaf (step [1] leaf leaf)))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
              (step [7, 15]
                (step [0]
                  (step [1] leaf (step [2] leaf leaf))
                  (step [1, 2] leaf (step [1] leaf leaf)))
                (step [7]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))))
            (step [14, 6]
              (step [7, 15]
                (step [0]
                  (step [1] leaf (step [2] leaf leaf))
                  (step [1, 2] leaf (step [1] leaf leaf)))
                (step [7]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))
              (step [5]
                (step [6]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
                (step [14]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))))
          (step [13]
            (step [0, 5]
              (step [1, 6]
                (step [2]
                  (step [2, 7] (step [14] leaf leaf) leaf)
                  (step [3, 7] (step [14] leaf leaf) (step [3] leaf leaf)))
                (step [6, 2]
                  (step [3, 7] (step [14] leaf leaf) (step [3] leaf leaf))
                  (step [1] (step [2] leaf leaf) (step [6] leaf leaf))))
              (step [5, 1]
                (step [2, 3]
                  (step [6, 7] (step [14] leaf leaf) (step [6] leaf leaf))
                  (step [2] leaf leaf))
                (step [0]
                  (step [1, 2] leaf (step [1] leaf leaf))
                  (step [5] leaf leaf))))
            (step [4, 5]
              (step [6]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
              (step [4]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))))
        (step [8, 9]
          (step [10, 11]
            (step [4, 5]
              (step [6]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
              (step [4]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))
            (step [10]
              (step [4, 5]
                (step [6]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
                (step [4]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))
              (step [4, 5]
                (step [6]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
                (step [4]
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                  (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))))
          (step [8]
            (step [4, 5]
              (step [6]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
              (step [4]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))))
            (step [4, 5]
              (step [6]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))
              (step [4]
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf))
                (step [0, 1] (step [2] leaf leaf) (step [0] leaf leaf)))))))))

theorem upper16 : Solvable 3 16 3 10 :=
  certify (t := tree16) (by decide +kernel)

#print axioms upper16

private def tree19 : Plan :=
  (step [0, 1, 2, 3, 4]
    (step [5, 6]
      (step [7, 8]
        (step [9, 10]
          (step [11]
            (step [12]
              (step [13]
                (step [14]
                  (step [15] leaf (step [16] leaf (step [17] leaf leaf)))
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf)))
                (step [14]
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf))
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf)))
              (step [13]
                (step [14]
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf))
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf))
                (step [14]
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf)
                  leaf)))
            (step [12]
              (step [13]
                (step [14]
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf))
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf))
                (step [14]
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf)
                  leaf))
              (step [13]
                (step [14]
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf)
                  leaf)
                leaf)))
          (step [9]
            (step [9, 11]
              (step [12, 13]
                (step [14]
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf))
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf))
                (step [12]
                  (step [12, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [9, 12]
                (step [13, 14]
                  (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                  (step [13] leaf leaf))
                leaf))
            (step [10, 11]
              (step [12, 13]
                (step [14]
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf))
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf))
                (step [12]
                  (step [12, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))))
        (step [7]
          (step [7, 9]
            (step [10, 11]
              (step [12, 13]
                (step [14]
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf))
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf))
                (step [12]
                  (step [12, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))
            (step [7, 10]
              (step [11, 12]
                (step [13, 14]
                  (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                  (step [13] leaf leaf))
                (step [11] leaf leaf))
              leaf))
          (step [8, 9]
            (step [10, 11]
              (step [12, 13]
                (step [14]
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf))
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf))
                (step [12]
                  (step [12, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))
            (step [8]
              (step [8, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                leaf)
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))))))
      (step [5]
        (step [5, 7]
          (step [8, 9]
            (step [10, 11]
              (step [12, 13]
                (step [14]
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf))
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf))
                (step [12]
                  (step [12, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))
            (step [8]
              (step [8, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                leaf)
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))))
          (step [5, 8]
            (step [9, 10]
              (step [11, 12]
                (step [13, 14]
                  (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                  (step [13] leaf leaf))
                (step [11] leaf leaf))
              (step [9] leaf leaf))
            leaf))
        (step [6, 7]
          (step [8, 9]
            (step [10, 11]
              (step [12, 13]
                (step [14]
                  (step [15]
                    (step [16] leaf (step [17] leaf leaf))
                    (step [16] (step [17] leaf leaf) leaf))
                  (step [15] (step [16] (step [17] leaf leaf) leaf) leaf))
                (step [12]
                  (step [12, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))
            (step [8]
              (step [8, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                leaf)
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))))
          (step [6]
            (step [6, 8]
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))
              leaf)
            (step [7, 8]
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))
              (step [7] leaf leaf))))))
    (step [5, 6, 7, 8, 9]
      (step [10, 11, 12]
        (step [13, 14]
          (step [15, 16]
            (step [17]
              (step [18]
                (step [0]
                  (step [1] leaf (step [2] leaf (step [3] leaf leaf)))
                  (step [1]
                    (step [2] leaf (step [3] leaf leaf))
                    (step [2] (step [3] leaf leaf) leaf)))
                (step [0]
                  (step [1]
                    (step [2] leaf (step [3] leaf leaf))
                    (step [2, 3] leaf (step [2] leaf leaf)))
                  (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))))
              (step [0, 1]
                (step [18]
                  (step [2] leaf (step [3] leaf leaf))
                  (step [2, 3] leaf (step [2] leaf leaf)))
                (step [0]
                  (step [0, 2] (step [3, 4] leaf (step [3] leaf leaf)) leaf)
                  (step [1, 2]
                    (step [3, 4] leaf (step [3] leaf leaf))
                    (step [1] leaf leaf)))))
            (step [15]
              (step [0, 15]
                (step [17, 18]
                  (step [1]
                    (step [2] leaf (step [3] leaf leaf))
                    (step [2, 3] leaf (step [2] leaf leaf)))
                  (step [17]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))))
                (step [1, 2]
                  (step [3, 4] (step [17] leaf leaf) (step [3] leaf leaf))
                  (step [1] leaf leaf)))
              (step [0, 16]
                (step [17, 18]
                  (step [1]
                    (step [2] leaf (step [3] leaf leaf))
                    (step [2, 3] leaf (step [2] leaf leaf)))
                  (step [17]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))))
                (step [16]
                  (step [1, 2]
                    (step [3, 4] (step [17] leaf leaf) (step [3] leaf leaf))
                    (step [1] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))))))
          (step [13]
            (step [13, 15]
              (step [0, 16]
                (step [17, 18]
                  (step [1]
                    (step [2] leaf (step [3] leaf leaf))
                    (step [2, 3] leaf (step [2] leaf leaf)))
                  (step [17]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))))
                (step [16]
                  (step [1, 2]
                    (step [3, 4] (step [17] leaf leaf) (step [3] leaf leaf))
                    (step [1] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))))
              (step [0, 1]
                (step [2, 3] leaf (step [2] leaf leaf))
                (step [0] leaf leaf)))
            (step [14, 15]
              (step [0, 16]
                (step [17, 18]
                  (step [1]
                    (step [2] leaf (step [3] leaf leaf))
                    (step [2, 3] leaf (step [2] leaf leaf)))
                  (step [17]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))))
                (step [16]
                  (step [1, 2]
                    (step [3, 4] (step [17] leaf leaf) (step [3] leaf leaf))
                    (step [1] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))))
              (step [14]
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))))))
        (step [10, 13]
          (step [11]
            (step [0, 11]
              (step [1, 14]
                (step [2, 15]
                  (step [3]
                    (step [3, 16] (step [17] leaf leaf) leaf)
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf)))
                  (step [15, 3]
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf))
                    (step [2] (step [3] leaf leaf) (step [15] leaf leaf))))
                (step [14, 2]
                  (step [3, 4]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [3] leaf leaf))
                  (step [1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [14] leaf leaf))))
              (step [11, 1]
                (step [2, 3]
                  (step [4, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [4] leaf leaf))
                  (step [2] leaf leaf))
                leaf))
            (step [0, 12]
              (step [1, 14]
                (step [2, 15]
                  (step [3]
                    (step [3, 16] (step [17] leaf leaf) leaf)
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf)))
                  (step [15, 3]
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf))
                    (step [2] (step [3] leaf leaf) (step [15] leaf leaf))))
                (step [14, 2]
                  (step [3, 4]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [3] leaf leaf))
                  (step [1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [14] leaf leaf))))
              (step [12, 1]
                (step [2, 3]
                  (step [4, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [4] leaf leaf))
                  (step [2] leaf leaf))
                (step [0]
                  (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                  (step [12] leaf leaf)))))
          (step [13, 11]
            (step [0, 12]
              (step [1, 14]
                (step [2, 15]
                  (step [3]
                    (step [3, 16] (step [17] leaf leaf) leaf)
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf)))
                  (step [15, 3]
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf))
                    (step [2] (step [3] leaf leaf) (step [15] leaf leaf))))
                (step [14, 2]
                  (step [3, 4]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [3] leaf leaf))
                  (step [1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [14] leaf leaf))))
              (step [12, 1]
                (step [2, 3]
                  (step [4, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [4] leaf leaf))
                  (step [2] leaf leaf))
                (step [0]
                  (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                  (step [12] leaf leaf))))
            (step [10]
              (step [11]
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf)))
              (step [13]
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf)))))))
      (step [5, 6]
        (step [10, 11, 12, 13, 14, 15]
          (step [7, 16]
            (step [8]
              (step [0, 8]
                (step [17, 18]
                  (step [1]
                    (step [2] leaf (step [3] leaf leaf))
                    (step [2, 3] leaf (step [2] leaf leaf)))
                  (step [17]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))))
                (step [1, 2]
                  (step [3, 4] (step [17] leaf leaf) (step [3] leaf leaf))
                  (step [1] leaf leaf)))
              (step [0, 9]
                (step [17, 18]
                  (step [1]
                    (step [2] leaf (step [3] leaf leaf))
                    (step [2, 3] leaf (step [2] leaf leaf)))
                  (step [17]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))))
                (step [9]
                  (step [1, 2]
                    (step [3, 4] (step [17] leaf leaf) (step [3] leaf leaf))
                    (step [1] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf)))))
            (step [16, 8]
              (step [0, 9]
                (step [17, 18]
                  (step [1]
                    (step [2] leaf (step [3] leaf leaf))
                    (step [2, 3] leaf (step [2] leaf leaf)))
                  (step [17]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))))
                (step [9]
                  (step [1, 2]
                    (step [3, 4] (step [17] leaf leaf) (step [3] leaf leaf))
                    (step [1] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))))
              (step [7]
                (step [8]
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf)))
                (step [16]
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))))))
          (step [0, 1]
            (step [2, 10]
              (step [3]
                (step [7, 11]
                  (step [8]
                    (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                    (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf)))
                  (step [11]
                    (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf))))
                (step [7, 11]
                  (step [8]
                    (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                    (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf)))
                  (step [11]
                    (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf)))))
              (step [10]
                (step [7, 11]
                  (step [8]
                    (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                    (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf)))
                  (step [11]
                    (step [12, 13] (step [14] leaf leaf) (step [12] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf))))
                (step [2, 3]
                  (step [7, 8] leaf (step [7] leaf leaf))
                  (step [2]
                    (step [7, 8] leaf (step [7] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf))))))
            (step [0]
              (step [10, 11]
                (step [12, 13]
                  (step [14]
                    (step [7, 8] leaf (step [7] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf)))
                  (step [12]
                    (step [7, 8] leaf (step [7] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf))))
                (step [10]
                  (step [7, 8] leaf (step [7] leaf leaf))
                  (step [7, 8] leaf (step [7] leaf leaf))))
              (step [10, 11]
                (step [12, 13]
                  (step [14]
                    (step [7, 8] leaf (step [7] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf)))
                  (step [12]
                    (step [7, 8] leaf (step [7] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf))))
                (step [10]
                  (step [7, 8] leaf (step [7] leaf leaf))
                  (step [7, 8] leaf (step [7] leaf leaf)))))))
        (step [5]
          (step [5, 7, 8, 9, 10, 11, 12]
            (step [0, 13]
              (step [1, 14]
                (step [2, 15]
                  (step [3]
                    (step [3, 16] (step [17] leaf leaf) leaf)
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf)))
                  (step [15, 3]
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf))
                    (step [2] (step [3] leaf leaf) (step [15] leaf leaf))))
                (step [14, 2]
                  (step [3, 4]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [3] leaf leaf))
                  (step [1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [14] leaf leaf))))
              (step [13, 1]
                (step [2, 3]
                  (step [4, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [4] leaf leaf))
                  (step [2] leaf leaf))
                (step [0]
                  (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                  (step [13] leaf leaf))))
            (step [5, 7]
              (step [8, 9]
                (step [10, 0]
                  (step [11]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf)))
                  (step [0]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [10, 11] leaf (step [10] leaf leaf))))
                (step [8]
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))))
              (step [0, 1]
                (step [2, 3] leaf (step [2] leaf leaf))
                (step [0] leaf leaf))))
          (step [6, 7, 8, 9, 10, 11, 12]
            (step [0, 13]
              (step [1, 14]
                (step [2, 15]
                  (step [3]
                    (step [3, 16] (step [17] leaf leaf) leaf)
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf)))
                  (step [15, 3]
                    (step [4, 16] (step [17] leaf leaf) (step [4] leaf leaf))
                    (step [2] (step [3] leaf leaf) (step [15] leaf leaf))))
                (step [14, 2]
                  (step [3, 4]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [3] leaf leaf))
                  (step [1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [14] leaf leaf))))
              (step [13, 1]
                (step [2, 3]
                  (step [4, 14]
                    (step [15, 16] (step [17] leaf leaf) (step [15] leaf leaf))
                    (step [4] leaf leaf))
                  (step [2] leaf leaf))
                (step [0]
                  (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                  (step [13] leaf leaf))))
            (step [6, 7]
              (step [8, 9]
                (step [10, 0]
                  (step [11]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf)))
                  (step [0]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [10, 11] leaf (step [10] leaf leaf))))
                (step [8]
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))))
              (step [6]
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf)))))))))

theorem upper19 : Solvable 3 19 3 11 :=
  certify (t := tree19) (by decide +kernel)

#print axioms upper19

private def tree21 : Plan :=
  (step [0, 1, 2, 3, 4]
    (step [5, 6]
      (step [7, 8]
        (step [9, 10]
          (step [11, 12]
            (step [13]
              (step [14]
                (step [15]
                  (step [16]
                    (step [17] leaf (step [18] leaf (step [19] leaf leaf)))
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf)))
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf)))
                (step [15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [16]
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf)
                    leaf)))
              (step [14]
                (step [15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [16]
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf)
                    leaf))
                (step [15]
                  (step [16]
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf)
                    leaf)
                  leaf)))
            (step [11]
              (step [11, 13]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [11, 14]
                  (step [15, 16]
                    (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                    (step [15] leaf leaf))
                  leaf))
              (step [12, 13]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [12]
                  (step [12, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))))))
          (step [9]
            (step [9, 11]
              (step [12, 13]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [12]
                  (step [12, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [9, 12]
                (step [13, 14]
                  (step [15, 16]
                    (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                    (step [15] leaf leaf))
                  (step [13] leaf leaf))
                leaf))
            (step [10, 11]
              (step [12, 13]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [12]
                  (step [12, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))))
        (step [7]
          (step [7, 9]
            (step [10, 11]
              (step [12, 13]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [12]
                  (step [12, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))
            (step [7, 10]
              (step [11, 12]
                (step [13, 14]
                  (step [15, 16]
                    (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                    (step [15] leaf leaf))
                  (step [13] leaf leaf))
                (step [11] leaf leaf))
              leaf))
          (step [8, 9]
            (step [10, 11]
              (step [12, 13]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [12]
                  (step [12, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))
            (step [8]
              (step [8, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                leaf)
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))))))
      (step [5]
        (step [5, 7]
          (step [8, 9]
            (step [10, 11]
              (step [12, 13]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [12]
                  (step [12, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))
            (step [8]
              (step [8, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                leaf)
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))))
          (step [5, 8]
            (step [9, 10]
              (step [11, 12]
                (step [13, 14]
                  (step [15, 16]
                    (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                    (step [15] leaf leaf))
                  (step [13] leaf leaf))
                (step [11] leaf leaf))
              (step [9] leaf leaf))
            leaf))
        (step [6, 7]
          (step [8, 9]
            (step [10, 11]
              (step [12, 13]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [12]
                  (step [12, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    leaf)
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))))
              (step [10]
                (step [10, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  leaf)
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))))
            (step [8]
              (step [8, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                leaf)
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))))
          (step [6]
            (step [6, 8]
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))
              leaf)
            (step [7, 8]
              (step [9, 10]
                (step [11, 12]
                  (step [13, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [13] leaf leaf))
                  (step [11] leaf leaf))
                (step [9] leaf leaf))
              (step [7] leaf leaf))))))
    (step [5, 6, 7, 8, 9]
      (step [10, 11, 12, 13]
        (step [0, 1]
          (step [14, 15]
            (step [2]
              (step [3]
                (step [16]
                  (step [17]
                    (step [18] leaf (step [19] leaf leaf))
                    (step [18] (step [19] leaf leaf) leaf))
                  (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                (step [4]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [16]
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf)
                    leaf)))
              (step [3]
                (step [4]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [16]
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf)
                    leaf))
                (step [4]
                  (step [16]
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf)
                    leaf)
                  leaf)))
            (step [14]
              (step [2]
                (step [3]
                  (step [16, 17]
                    (step [18, 19] leaf (step [18] leaf leaf))
                    (step [16] leaf leaf))
                  (step [4, 14]
                    (step [16, 17]
                      (step [18, 19] leaf (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf))
                (step [3, 4]
                  (step [14, 16]
                    (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                    leaf)
                  (step [3] leaf leaf)))
              (step [2]
                (step [3]
                  (step [3, 15]
                    (step [16, 17]
                      (step [18, 19] leaf (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [4, 15]
                    (step [16, 17]
                      (step [18, 19] leaf (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [4] leaf leaf)))
                (step [3, 4]
                  (step [15, 16]
                    (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                    (step [15] leaf leaf))
                  (step [3] leaf leaf)))))
          (step [0]
            (step [0, 2]
              (step [3, 4]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [3]
                  (step [3, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    leaf)
                  (step [4, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [4] leaf leaf))))
              (step [0, 3]
                (step [4, 14]
                  (step [15, 16]
                    (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                    (step [15] leaf leaf))
                  (step [4] leaf leaf))
                leaf))
            (step [1, 2]
              (step [3, 4]
                (step [14, 15]
                  (step [16]
                    (step [17]
                      (step [18] leaf (step [19] leaf leaf))
                      (step [18] (step [19] leaf leaf) leaf))
                    (step [17] (step [18] (step [19] leaf leaf) leaf) leaf))
                  (step [14]
                    (step [14, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))))
                (step [3]
                  (step [3, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    leaf)
                  (step [4, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [4] leaf leaf))))
              (step [1]
                (step [1, 3]
                  (step [4, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [4] leaf leaf))
                  leaf)
                (step [2, 3]
                  (step [4, 14]
                    (step [15, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [15] leaf leaf))
                    (step [4] leaf leaf))
                  (step [2] leaf leaf))))))
        (step [10, 14]
          (step [11, 15]
            (step [12]
              (step [0, 12]
                (step [1, 16]
                  (step [2, 17]
                    (step [3]
                      (step [3, 18] (step [19] leaf leaf) leaf)
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf)))
                    (step [17, 3]
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf))
                      (step [2] (step [3] leaf leaf) (step [17] leaf leaf))))
                  (step [16, 2]
                    (step [3, 4]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] leaf (step [2] leaf leaf))
                      (step [16] leaf leaf))))
                (step [12, 1]
                  (step [2, 3]
                    (step [4, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  leaf))
              (step [0, 13]
                (step [1, 16]
                  (step [2, 17]
                    (step [3]
                      (step [3, 18] (step [19] leaf leaf) leaf)
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf)))
                    (step [17, 3]
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf))
                      (step [2] (step [3] leaf leaf) (step [17] leaf leaf))))
                  (step [16, 2]
                    (step [3, 4]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] leaf (step [2] leaf leaf))
                      (step [16] leaf leaf))))
                (step [13, 1]
                  (step [2, 3]
                    (step [4, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [13] leaf leaf)))))
            (step [15, 12]
              (step [0, 13]
                (step [1, 16]
                  (step [2, 17]
                    (step [3]
                      (step [3, 18] (step [19] leaf leaf) leaf)
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf)))
                    (step [17, 3]
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf))
                      (step [2] (step [3] leaf leaf) (step [17] leaf leaf))))
                  (step [16, 2]
                    (step [3, 4]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] leaf (step [2] leaf leaf))
                      (step [16] leaf leaf))))
                (step [13, 1]
                  (step [2, 3]
                    (step [4, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [13] leaf leaf))))
              (step [11]
                (step [12]
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf)))
                (step [15]
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] leaf (step [2] leaf leaf))
                    (step [0] leaf leaf))))))
          (step [14, 11]
            (step [12, 13]
              (step [0, 15]
                (step [1, 16]
                  (step [2, 17]
                    (step [3]
                      (step [3, 18] (step [19] leaf leaf) leaf)
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf)))
                    (step [17, 3]
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf))
                      (step [2] (step [3] leaf leaf) (step [17] leaf leaf))))
                  (step [16, 2]
                    (step [3, 4]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] leaf (step [2] leaf leaf))
                      (step [16] leaf leaf))))
                (step [15, 1]
                  (step [2, 3]
                    (step [4, 16]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [15] leaf leaf))))
              (step [12]
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))))
            (step [10]
              (step [0, 1]
                (step [2, 3]
                  (step [11, 12] leaf (step [11] leaf leaf))
                  (step [2]
                    (step [11, 12] leaf (step [11] leaf leaf))
                    (step [11, 12] leaf (step [11] leaf leaf))))
                (step [0]
                  (step [11, 12] leaf (step [11] leaf leaf))
                  (step [11, 12] leaf (step [11] leaf leaf))))
              (step [14]
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf)))))))
      (step [10, 11, 12, 13, 14, 15, 16]
        (step [5, 6]
          (step [0, 1]
            (step [2]
              (step [3]
                (step [7]
                  (step [8]
                    (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                    (step [3, 9]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf))
                  (step [3, 8]
                    (step [9, 17]
                      (step [18, 19] leaf (step [18] leaf leaf))
                      (step [9] leaf leaf))
                    leaf))
                (step [7]
                  (step [8]
                    (step [4, 8]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      leaf)
                    (step [4, 9]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [4] leaf leaf)))
                  (step [4, 8]
                    (step [9, 17]
                      (step [18, 19] leaf (step [18] leaf leaf))
                      (step [9] leaf leaf))
                    (step [4] leaf leaf))))
              (step [7]
                (step [8]
                  (step [3, 4]
                    (step [8, 17] (step [18, 19] leaf (step [18] leaf leaf)) leaf)
                    (step [3] leaf leaf))
                  (step [3, 4]
                    (step [9, 17]
                      (step [18, 19] leaf (step [18] leaf leaf))
                      (step [9] leaf leaf))
                    (step [3] leaf leaf)))
                (step [3, 4]
                  (step [8, 9]
                    (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                    (step [8] leaf leaf))
                  (step [3] leaf leaf))))
            (step [0]
              (step [0, 2]
                (step [3, 4]
                  (step [7, 17]
                    (step [8]
                      (step [8, 18] (step [19] leaf leaf) leaf)
                      (step [9, 18] (step [19] leaf leaf) (step [9] leaf leaf)))
                    (step [17, 8]
                      (step [9, 18] (step [19] leaf leaf) (step [9] leaf leaf))
                      (step [7] (step [8] leaf leaf) (step [17] leaf leaf))))
                  (step [3]
                    (step [7, 8] leaf (step [7] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf))))
                (step [7, 8] leaf (step [7] leaf leaf)))
              (step [1, 2]
                (step [3, 4]
                  (step [7, 17]
                    (step [8]
                      (step [8, 18] (step [19] leaf leaf) leaf)
                      (step [9, 18] (step [19] leaf leaf) (step [9] leaf leaf)))
                    (step [17, 8]
                      (step [9, 18] (step [19] leaf leaf) (step [9] leaf leaf))
                      (step [7] (step [8] leaf leaf) (step [17] leaf leaf))))
                  (step [3]
                    (step [7, 8] leaf (step [7] leaf leaf))
                    (step [7, 8] leaf (step [7] leaf leaf))))
                (step [1]
                  (step [7, 8] leaf (step [7] leaf leaf))
                  (step [7, 8] leaf (step [7] leaf leaf))))))
          (step [5]
            (step [5, 7]
              (step [0, 8]
                (step [1, 9]
                  (step [2, 17]
                    (step [3]
                      (step [3, 18] (step [19] leaf leaf) leaf)
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf)))
                    (step [17, 3]
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf))
                      (step [2] (step [3] leaf leaf) (step [17] leaf leaf))))
                  (step [9, 2]
                    (step [3, 4]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] leaf (step [2] leaf leaf))
                      (step [9] leaf leaf))))
                (step [8, 1]
                  (step [2, 3]
                    (step [4, 9]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [8] leaf leaf))))
              (step [0, 1]
                (step [2, 3] leaf (step [2] leaf leaf))
                (step [0] leaf leaf)))
            (step [6, 7]
              (step [0, 8]
                (step [1, 9]
                  (step [2, 17]
                    (step [3]
                      (step [3, 18] (step [19] leaf leaf) leaf)
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf)))
                    (step [17, 3]
                      (step [4, 18] (step [19] leaf leaf) (step [4] leaf leaf))
                      (step [2] (step [3] leaf leaf) (step [17] leaf leaf))))
                  (step [9, 2]
                    (step [3, 4]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] leaf (step [2] leaf leaf))
                      (step [9] leaf leaf))))
                (step [8, 1]
                  (step [2, 3]
                    (step [4, 9]
                      (step [17, 18] (step [19] leaf leaf) (step [17] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2] (step [3] leaf leaf) (step [1] leaf leaf))
                    (step [8] leaf leaf))))
              (step [6]
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] leaf (step [2] leaf leaf))
                  (step [0] leaf leaf))))))
        (step [5, 6]
          (step [7, 0]
            (step [8]
              (step [1, 2]
                (step [3]
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf)))
                (step [1]
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))))
              (step [1, 2]
                (step [3]
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf)))
                (step [1]
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf)))))
            (step [0]
              (step [1, 2]
                (step [3]
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf)))
                (step [1]
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))))
              (step [7, 8]
                (step [10, 11]
                  (step [12, 13]
                    (step [14, 15] leaf (step [14] leaf leaf))
                    (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [7]
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))))))
          (step [5]
            (step [0, 1]
              (step [2, 3]
                (step [10, 11]
                  (step [12, 13]
                    (step [14, 15] leaf (step [14] leaf leaf))
                    (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [2]
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))))
              (step [0]
                (step [10, 11]
                  (step [12, 13]
                    (step [14, 15] leaf (step [14] leaf leaf))
                    (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [10, 11]
                  (step [12, 13]
                    (step [14, 15] leaf (step [14] leaf leaf))
                    (step [12] leaf leaf))
                  (step [10] leaf leaf))))
            (step [0, 1]
              (step [2, 3]
                (step [10, 11]
                  (step [12, 13]
                    (step [14, 15] leaf (step [14] leaf leaf))
                    (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [2]
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))
                  (step [10, 11]
                    (step [12, 13]
                      (step [14, 15] leaf (step [14] leaf leaf))
                      (step [12] leaf leaf))
                    (step [10] leaf leaf))))
              (step [0]
                (step [10, 11]
                  (step [12, 13]
                    (step [14, 15] leaf (step [14] leaf leaf))
                    (step [12] leaf leaf))
                  (step [10] leaf leaf))
                (step [10, 11]
                  (step [12, 13]
                    (step [14, 15] leaf (step [14] leaf leaf))
                    (step [12] leaf leaf))
                  (step [10] leaf leaf)))))))))

theorem upper21 : Solvable 3 21 3 12 :=
  certify (t := tree21) (by decide +kernel)

#print axioms upper21

private def tree24 : Plan :=
  (step [0, 1, 2, 3, 4, 5]
    (step [6, 7]
      (step [8, 9]
        (step [10, 11]
          (step [12, 13]
            (step [14, 15]
              (step [16]
                (step [17]
                  (step [18]
                    (step [19]
                      (step [20] leaf (step [21] leaf (step [22] leaf leaf)))
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf)))
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf)))
                  (step [18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [19]
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf)
                      leaf)))
                (step [17]
                  (step [18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [19]
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf)
                      leaf))
                  (step [18]
                    (step [19]
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf)
                      leaf)
                    leaf)))
              (step [14]
                (step [14, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [14, 17]
                    (step [18, 19]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [18] leaf leaf))
                    leaf))
                (step [15, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [15]
                    (step [15, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))))
            (step [12]
              (step [12, 14]
                (step [15, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [15]
                    (step [15, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [12, 15]
                  (step [16, 17]
                    (step [18, 19]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [18] leaf leaf))
                    (step [16] leaf leaf))
                  leaf))
              (step [13, 14]
                (step [15, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [15]
                    (step [15, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [13]
                  (step [13, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))))))
          (step [10]
            (step [10, 12]
              (step [13, 14]
                (step [15, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [15]
                    (step [15, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [13]
                  (step [13, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))))
              (step [10, 13]
                (step [14, 15]
                  (step [16, 17]
                    (step [18, 19]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [18] leaf leaf))
                    (step [16] leaf leaf))
                  (step [14] leaf leaf))
                leaf))
            (step [11, 12]
              (step [13, 14]
                (step [15, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [15]
                    (step [15, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [13]
                  (step [13, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))))
              (step [11]
                (step [11, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  leaf)
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))))))
        (step [8]
          (step [8, 10]
            (step [11, 12]
              (step [13, 14]
                (step [15, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [15]
                    (step [15, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [13]
                  (step [13, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))))
              (step [11]
                (step [11, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  leaf)
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))))
            (step [8, 11]
              (step [12, 13]
                (step [14, 15]
                  (step [16, 17]
                    (step [18, 19]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [18] leaf leaf))
                    (step [16] leaf leaf))
                  (step [14] leaf leaf))
                (step [12] leaf leaf))
              leaf))
          (step [9, 10]
            (step [11, 12]
              (step [13, 14]
                (step [15, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [15]
                    (step [15, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [13]
                  (step [13, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))))
              (step [11]
                (step [11, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  leaf)
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))))
            (step [9]
              (step [9, 11]
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))
                leaf)
              (step [10, 11]
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))
                (step [10] leaf leaf))))))
      (step [6]
        (step [6, 8]
          (step [9, 10]
            (step [11, 12]
              (step [13, 14]
                (step [15, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [15]
                    (step [15, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [13]
                  (step [13, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))))
              (step [11]
                (step [11, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  leaf)
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))))
            (step [9]
              (step [9, 11]
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))
                leaf)
              (step [10, 11]
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))
                (step [10] leaf leaf))))
          (step [6, 9]
            (step [10, 11]
              (step [12, 13]
                (step [14, 15]
                  (step [16, 17]
                    (step [18, 19]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [18] leaf leaf))
                    (step [16] leaf leaf))
                  (step [14] leaf leaf))
                (step [12] leaf leaf))
              (step [10] leaf leaf))
            leaf))
        (step [7, 8]
          (step [9, 10]
            (step [11, 12]
              (step [13, 14]
                (step [15, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [15]
                    (step [15, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [13]
                  (step [13, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))))
              (step [11]
                (step [11, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  leaf)
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))))
            (step [9]
              (step [9, 11]
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))
                leaf)
              (step [10, 11]
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))
                (step [10] leaf leaf))))
          (step [7]
            (step [7, 9]
              (step [10, 11]
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))
                (step [10] leaf leaf))
              leaf)
            (step [8, 9]
              (step [10, 11]
                (step [12, 13]
                  (step [14, 15]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [14] leaf leaf))
                  (step [12] leaf leaf))
                (step [10] leaf leaf))
              (step [8] leaf leaf))))))
    (step [6, 7, 8, 9, 10, 11]
      (step [12, 13, 14, 15]
        (step [0, 1]
          (step [2, 3]
            (step [4]
              (step [4, 16]
                (step [17]
                  (step [18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [19]
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf)
                      leaf))
                  (step [18]
                    (step [19]
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf)
                      leaf)
                    leaf))
                (step [4, 17]
                  (step [18, 19]
                    (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                    (step [18] leaf leaf))
                  leaf))
              (step [5, 16]
                (step [17]
                  (step [18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [19]
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf)
                      leaf))
                  (step [18]
                    (step [19]
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf)
                      leaf)
                    leaf))
                (step [5]
                  (step [5, 17]
                    (step [18, 19]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [18] leaf leaf))
                    leaf)
                  (step [16, 17]
                    (step [18, 19]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [18] leaf leaf))
                    (step [16] leaf leaf)))))
            (step [2]
              (step [2, 4]
                (step [5, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [5]
                    (step [5, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [2, 5]
                  (step [16, 17]
                    (step [18, 19]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [18] leaf leaf))
                    (step [16] leaf leaf))
                  leaf))
              (step [3, 4]
                (step [5, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [5]
                    (step [5, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [3]
                  (step [3, 5]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [4, 5]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [4] leaf leaf))))))
          (step [0]
            (step [0, 2]
              (step [3, 4]
                (step [5, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [5]
                    (step [5, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [3]
                  (step [3, 5]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [4, 5]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [4] leaf leaf))))
              (step [0, 3]
                (step [4, 5]
                  (step [16, 17]
                    (step [18, 19]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [18] leaf leaf))
                    (step [16] leaf leaf))
                  (step [4] leaf leaf))
                leaf))
            (step [1, 2]
              (step [3, 4]
                (step [5, 16]
                  (step [17, 18]
                    (step [19]
                      (step [20]
                        (step [21] leaf (step [22] leaf leaf))
                        (step [21] (step [22] leaf leaf) leaf))
                      (step [20] (step [21] (step [22] leaf leaf) leaf) leaf))
                    (step [17]
                      (step [17, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))))
                  (step [5]
                    (step [5, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      leaf)
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))))
                (step [3]
                  (step [3, 5]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    leaf)
                  (step [4, 5]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [4] leaf leaf))))
              (step [1]
                (step [1, 3]
                  (step [4, 5]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [4] leaf leaf))
                  leaf)
                (step [2, 3]
                  (step [4, 5]
                    (step [16, 17]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [16] leaf leaf))
                    (step [4] leaf leaf))
                  (step [2] leaf leaf))))))
        (step [12, 16]
          (step [13, 17]
            (step [14]
              (step [0, 14]
                (step [1, 18]
                  (step [2, 19]
                    (step [3, 20]
                      (step [4]
                        (step [4, 21] (step [22] leaf leaf) leaf)
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf)))
                      (step [20, 4]
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf))
                        (step [3] (step [4] leaf leaf) (step [20] leaf leaf))))
                    (step [19, 3]
                      (step [4, 5]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [4] leaf leaf))
                      (step [2]
                        (step [3, 4] leaf (step [3] leaf leaf))
                        (step [19] leaf leaf))))
                  (step [18, 2]
                    (step [3, 4]
                      (step [5, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [18] leaf leaf))))
                (step [14, 1]
                  (step [2, 3]
                    (step [4, 5]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  leaf))
              (step [0, 15]
                (step [1, 18]
                  (step [2, 19]
                    (step [3, 20]
                      (step [4]
                        (step [4, 21] (step [22] leaf leaf) leaf)
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf)))
                      (step [20, 4]
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf))
                        (step [3] (step [4] leaf leaf) (step [20] leaf leaf))))
                    (step [19, 3]
                      (step [4, 5]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [4] leaf leaf))
                      (step [2]
                        (step [3, 4] leaf (step [3] leaf leaf))
                        (step [19] leaf leaf))))
                  (step [18, 2]
                    (step [3, 4]
                      (step [5, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [18] leaf leaf))))
                (step [15, 1]
                  (step [2, 3]
                    (step [4, 5]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2]
                      (step [3, 4] leaf (step [3] leaf leaf))
                      (step [1] leaf leaf))
                    (step [15] leaf leaf)))))
            (step [17, 14]
              (step [0, 15]
                (step [1, 18]
                  (step [2, 19]
                    (step [3, 20]
                      (step [4]
                        (step [4, 21] (step [22] leaf leaf) leaf)
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf)))
                      (step [20, 4]
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf))
                        (step [3] (step [4] leaf leaf) (step [20] leaf leaf))))
                    (step [19, 3]
                      (step [4, 5]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [4] leaf leaf))
                      (step [2]
                        (step [3, 4] leaf (step [3] leaf leaf))
                        (step [19] leaf leaf))))
                  (step [18, 2]
                    (step [3, 4]
                      (step [5, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [18] leaf leaf))))
                (step [15, 1]
                  (step [2, 3]
                    (step [4, 5]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2]
                      (step [3, 4] leaf (step [3] leaf leaf))
                      (step [1] leaf leaf))
                    (step [15] leaf leaf))))
              (step [13]
                (step [14]
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf)))
                (step [17]
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))))))
          (step [16, 13]
            (step [14, 15]
              (step [0, 17]
                (step [1, 18]
                  (step [2, 19]
                    (step [3, 20]
                      (step [4]
                        (step [4, 21] (step [22] leaf leaf) leaf)
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf)))
                      (step [20, 4]
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf))
                        (step [3] (step [4] leaf leaf) (step [20] leaf leaf))))
                    (step [19, 3]
                      (step [4, 5]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [4] leaf leaf))
                      (step [2]
                        (step [3, 4] leaf (step [3] leaf leaf))
                        (step [19] leaf leaf))))
                  (step [18, 2]
                    (step [3, 4]
                      (step [5, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [18] leaf leaf))))
                (step [17, 1]
                  (step [2, 3]
                    (step [4, 5]
                      (step [18, 19]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [18] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2]
                      (step [3, 4] leaf (step [3] leaf leaf))
                      (step [1] leaf leaf))
                    (step [17] leaf leaf))))
              (step [14]
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf))))
            (step [12]
              (step [0, 1]
                (step [2, 3]
                  (step [4]
                    (step [13, 14] leaf (step [13] leaf leaf))
                    (step [13, 14] leaf (step [13] leaf leaf)))
                  (step [2]
                    (step [13, 14] leaf (step [13] leaf leaf))
                    (step [13, 14] leaf (step [13] leaf leaf))))
                (step [0]
                  (step [13, 14] leaf (step [13] leaf leaf))
                  (step [13, 14] leaf (step [13] leaf leaf))))
              (step [16]
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf)))))))
      (step [12, 13, 14, 15, 16, 17, 18, 19]
        (step [6, 7]
          (step [8, 9]
            (step [10]
              (step [0, 1]
                (step [2, 3]
                  (step [4]
                    (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                    (step [5, 10]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      leaf))
                  (step [2]
                    (step [2, 4]
                      (step [5, 10]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      leaf)
                    (step [3, 4]
                      (step [5, 10]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [3] leaf leaf))))
                (step [0]
                  (step [0, 2]
                    (step [3, 4]
                      (step [5, 10]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [3] leaf leaf))
                    leaf)
                  (step [1, 2]
                    (step [3, 4]
                      (step [5, 10]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        leaf)
                      (step [3] leaf leaf))
                    (step [1] leaf leaf))))
              (step [0, 1]
                (step [2, 3]
                  (step [4]
                    (step [4, 11]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      leaf)
                    (step [5, 11]
                      (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                      (step [5] leaf leaf)))
                  (step [2]
                    (step [2, 4]
                      (step [5, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      leaf)
                    (step [3, 4]
                      (step [5, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))))
                (step [0]
                  (step [0, 2]
                    (step [3, 4]
                      (step [5, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    leaf)
                  (step [1, 2]
                    (step [3, 4]
                      (step [5, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1] leaf leaf)))))
            (step [8]
              (step [0, 8]
                (step [1, 10]
                  (step [2, 11]
                    (step [3, 20]
                      (step [4]
                        (step [4, 21] (step [22] leaf leaf) leaf)
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf)))
                      (step [20, 4]
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf))
                        (step [3] (step [4] leaf leaf) (step [20] leaf leaf))))
                    (step [11, 3]
                      (step [4, 5]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [4] leaf leaf))
                      (step [2]
                        (step [3, 4] leaf (step [3] leaf leaf))
                        (step [11] leaf leaf))))
                  (step [10, 2]
                    (step [3, 4]
                      (step [5, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [10] leaf leaf))))
                (step [8, 1]
                  (step [2, 3]
                    (step [4, 5]
                      (step [10, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [10] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  leaf))
              (step [0, 9]
                (step [1, 10]
                  (step [2, 11]
                    (step [3, 20]
                      (step [4]
                        (step [4, 21] (step [22] leaf leaf) leaf)
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf)))
                      (step [20, 4]
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf))
                        (step [3] (step [4] leaf leaf) (step [20] leaf leaf))))
                    (step [11, 3]
                      (step [4, 5]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [4] leaf leaf))
                      (step [2]
                        (step [3, 4] leaf (step [3] leaf leaf))
                        (step [11] leaf leaf))))
                  (step [10, 2]
                    (step [3, 4]
                      (step [5, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [10] leaf leaf))))
                (step [9, 1]
                  (step [2, 3]
                    (step [4, 5]
                      (step [10, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [10] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2]
                      (step [3, 4] leaf (step [3] leaf leaf))
                      (step [1] leaf leaf))
                    (step [9] leaf leaf))))))
          (step [6]
            (step [6, 8]
              (step [0, 9]
                (step [1, 10]
                  (step [2, 11]
                    (step [3, 20]
                      (step [4]
                        (step [4, 21] (step [22] leaf leaf) leaf)
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf)))
                      (step [20, 4]
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf))
                        (step [3] (step [4] leaf leaf) (step [20] leaf leaf))))
                    (step [11, 3]
                      (step [4, 5]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [4] leaf leaf))
                      (step [2]
                        (step [3, 4] leaf (step [3] leaf leaf))
                        (step [11] leaf leaf))))
                  (step [10, 2]
                    (step [3, 4]
                      (step [5, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [10] leaf leaf))))
                (step [9, 1]
                  (step [2, 3]
                    (step [4, 5]
                      (step [10, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [10] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2]
                      (step [3, 4] leaf (step [3] leaf leaf))
                      (step [1] leaf leaf))
                    (step [9] leaf leaf))))
              (step [0, 1]
                (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                (step [0] leaf leaf)))
            (step [7, 8]
              (step [0, 9]
                (step [1, 10]
                  (step [2, 11]
                    (step [3, 20]
                      (step [4]
                        (step [4, 21] (step [22] leaf leaf) leaf)
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf)))
                      (step [20, 4]
                        (step [5, 21] (step [22] leaf leaf) (step [5] leaf leaf))
                        (step [3] (step [4] leaf leaf) (step [20] leaf leaf))))
                    (step [11, 3]
                      (step [4, 5]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [4] leaf leaf))
                      (step [2]
                        (step [3, 4] leaf (step [3] leaf leaf))
                        (step [11] leaf leaf))))
                  (step [10, 2]
                    (step [3, 4]
                      (step [5, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [5] leaf leaf))
                      (step [3] leaf leaf))
                    (step [1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [10] leaf leaf))))
                (step [9, 1]
                  (step [2, 3]
                    (step [4, 5]
                      (step [10, 11]
                        (step [20, 21] (step [22] leaf leaf) (step [20] leaf leaf))
                        (step [10] leaf leaf))
                      (step [4] leaf leaf))
                    (step [2] leaf leaf))
                  (step [0]
                    (step [1, 2]
                      (step [3, 4] leaf (step [3] leaf leaf))
                      (step [1] leaf leaf))
                    (step [9] leaf leaf))))
              (step [7]
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf))))))
        (step [12, 13]
          (step [14, 15]
            (step [16, 17]
              (step [18]
                (step [6, 7]
                  (step [8, 9]
                    (step [10]
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf)))
                    (step [8]
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))))
                  (step [6]
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))))
                (step [6, 7]
                  (step [8, 9]
                    (step [10]
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf)))
                    (step [8]
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))))
                  (step [6]
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf)))))
              (step [16]
                (step [6, 7]
                  (step [8, 9]
                    (step [10]
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf)))
                    (step [8]
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))))
                  (step [6]
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))))
                (step [6, 7]
                  (step [8, 9]
                    (step [10]
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf)))
                    (step [8]
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))
                      (step [0, 1]
                        (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                        (step [0] leaf leaf))))
                  (step [6]
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))))))
            (step [14]
              (step [6, 7]
                (step [8, 9]
                  (step [10]
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf)))
                  (step [8]
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))))
                (step [6]
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))))
              (step [6, 7]
                (step [8, 9]
                  (step [10]
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf)))
                  (step [8]
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))
                    (step [0, 1]
                      (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                      (step [0] leaf leaf))))
                (step [6]
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))))))
          (step [12]
            (step [6, 7]
              (step [8, 9]
                (step [10]
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf)))
                (step [8]
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))))
              (step [6]
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf))))
            (step [6, 7]
              (step [8, 9]
                (step [10]
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf)))
                (step [8]
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))
                  (step [0, 1]
                    (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                    (step [0] leaf leaf))))
              (step [6]
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf))
                (step [0, 1]
                  (step [2, 3] (step [4] leaf leaf) (step [2] leaf leaf))
                  (step [0] leaf leaf)))))))))

theorem upper24 : Solvable 3 24 3 13 :=
  certify (t := tree24) (by decide +kernel)

#print axioms upper24

end HHW.Budget.Equal.Three
