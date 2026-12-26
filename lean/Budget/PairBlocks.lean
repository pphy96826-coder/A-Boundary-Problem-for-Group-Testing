import Budget.PairDense
import Budget.EqualFamily

/-!
# Compressing completed groups with a known good item

A completed group has returned a positive answer on each of its
internal pairs, hence contains at most one good item. Each time one
singleton is tested in such a group, a defective can be removed. The
singleton-and-pair construction will be padded by the caller.
-/

namespace HHW.ExactPairs.Group

open HHW.Lower (Valid)

def Full (A X : List Nat) := ∀ i ∈ A, ∀ j ∈ A, i ≠ j → i ∈ X ∨ j ∈ X
def Done (R : List (List Nat)) (X : List Nat) := ∀ A ∈ R, Full A X
def extras (R : List (List Nat)) : Nat := R.flatten.length - R.length

structure Fits (U : List Nat) (R : List (List Nat)) : Prop where
  unique : U.Nodup
  apart : R.flatten.Nodup
  sub : R.flatten ⊆ U
  size : ∀ A ∈ R, 1 ≤ A.length

variable {U A B X Y : List Nat} {R : List (List Nat)} {P : List Nat → Prop}
  {a b d h k n : Nat}

theorem group_size (size : ∀ A ∈ R, 1 ≤ A.length) : R.length ≤ R.flatten.length := by
  induction R with
  | nil => simp
  | cons A R ih =>
    have ha := size _ (.head _)
    have prev := ih (fun _ m => size _ (.tail _ m))
    simp only [List.length_cons,List.flatten_cons,List.length_append]
    omega

theorem Fits.tail (f : Fits U (A :: R)) : Fits U R := by
  have nd := f.apart
  rw [List.flatten_cons,List.nodup_append] at nd
  refine ⟨f.unique,nd.2.1,?_,fun B h => f.size B (.tail _ h)⟩
  intro i hi
  apply f.sub
  rw [List.flatten_cons]
  exact List.mem_append_right _ hi

theorem Fits.head (f : Fits U (A :: R)) : A.Nodup := by
  have nd := f.apart
  rw [List.flatten_cons,List.nodup_append] at nd
  exact nd.1

theorem Fits.head_sub (f : Fits U (A :: R)) : A ⊆ U := by
  intro i hi
  apply f.sub
  rw [List.flatten_cons]
  exact List.mem_append_left _ hi

theorem Fits.fresh (f : Fits U (A :: R)) (m : a ∈ A) : a ∉ R.flatten := by
  have nd := f.apart
  rw [List.flatten_cons,List.nodup_append] at nd
  exact fun s => nd.2.2 a m a s rfl

theorem Fits.card (f : Fits U R) : extras R + R.length = R.flatten.length :=
  Nat.sub_add_cancel (group_size f.size)

theorem Done.tail (x : Done (A :: R) X) : Done R X :=
  fun B b => x B (.tail _ b)

theorem Done.head (x : Done (A :: R) X) : Full A X := x _ (.head _)

private theorem peeled (f : Fits U (A :: R)) (mem : a ∈ A) (size : 2 ≤ A.length) :
    Fits (U.erase a) (A.erase a :: R) := by
  have nd := f.apart
  rw [List.flatten_cons,List.nodup_append] at nd
  refine ⟨f.unique.erase a,?_,?_,?_⟩
  · rw [List.flatten_cons,List.nodup_append]
    exact ⟨nd.1.erase a, nd.2.1,
      fun i hi j hj => nd.2.2 i (List.erase_subset hi) j hj⟩
  · intro i hi
    rw [List.flatten_cons] at hi
    apply f.unique.mem_erase_iff.mpr
    rcases List.mem_append.mp hi with left | right
    · obtain ⟨ne,ia⟩ := nd.1.mem_erase_iff.mp left
      exact ⟨ne,f.head_sub ia⟩
    · exact ⟨fun eq => f.fresh mem (eq ▸ right),f.tail.sub right⟩
  · intro B m
    rcases List.mem_cons.mp m with rfl | old
    · rw [List.length_erase_of_mem mem]
      omega
    · exact f.tail.size _ old

private theorem strip (f : Fits U (A :: R)) (mem : a ∈ A)
    (hx : Valid U d [] X ∧ Done (A :: R) X) (ax : a ∈ X) :
    Valid (U.erase a) (d-1) [] (X.erase a) ∧ Done (A.erase a :: R) (X.erase a) := by
  have nd := hx.1.1
  refine ⟨⟨nd.erase a,?_,?_,by simp⟩,?_⟩
  · intro i hi
    obtain ⟨ne,ix⟩ := nd.mem_erase_iff.mp hi
    exact f.unique.mem_erase_iff.mpr ⟨ne,hx.1.2.1 ix⟩
  · rw [List.length_erase_of_mem ax,hx.1.2.2.1]
  · intro B bm i hi j hj ne
    have other (z : Nat) (hz : z ∈ B) : z ≠ a := by
      rcases List.mem_cons.mp bm with rfl | old
      · exact (f.head.mem_erase_iff.mp hz).1
      · exact fun eq => f.fresh mem (List.mem_flatten.mpr ⟨B,old,eq ▸ hz⟩)
    have before : i ∈ X ∨ j ∈ X := by
      rcases List.mem_cons.mp bm with rfl | old
      · exact hx.2.head _ (List.erase_subset hi) _ (List.erase_subset hj) ne
      · exact hx.2.tail _ old i hi j hj ne
    exact before.imp (fun m => nd.mem_erase_iff.mpr ⟨other i hi,m⟩)
      (fun m => nd.mem_erase_iff.mpr ⟨other j hj,m⟩)

/-- Solve an arbitrary family in an arbitrary universe by folding
    disjoint completed groups and applying an unrestricted layer with
    the same zero allowance for larger tests. -/
theorem fold (f : Fits U R) (spec : ∀ X, P X → Valid U d [] X ∧ Done R X)
    (tail : Budget.Solvable 0 (U.length-extras R) (d-extras R) h) :
    Budget.Tree 0 (h+extras R) P := by
  generalize eq : R.flatten.length = k
  induction k using Nat.strongRecOn generalizing R U P d with
  | ind k ih =>
    cases R with
    | nil =>
      simp [extras] at tail ⊢
      exact Budget.Tree.mono ((Budget.Equal.full_iff f.unique).mpr tail) (fun X hx => (spec X hx).1)
    | cons A R =>
      have card := f.card
      have nr := f.tail.card
      have non := f.size _ (.head _)
      by_cases small : A.length = 1
      · have e : extras (A :: R) = extras R := by
          rw [List.flatten_cons,List.length_append,List.length_cons] at card
          omega
        rw [e] at tail ⊢
        have lt : R.flatten.length < k := by
          rw [List.flatten_cons,List.length_append] at eq
          omega
        exact ih _ lt f.tail (fun X hx => ⟨(spec X hx).1,(spec X hx).2.tail⟩) tail rfl
      have big : 2 ≤ A.length := by omega
      have drop (x : Nat) (xa : x ∈ A) (Q : List Nat → Prop)
          (step : ∀ X, Q X → P X ∧ x ∈ X) :
          Budget.Tree 0 (h+extras (A :: R)-1) Q := by
        have f' := peeled f xa big
        have prev := f'.card
        rw [List.flatten_cons,List.length_append,List.length_erase_of_mem xa,List.length_cons] at prev
        have more := card
        rw [List.flatten_cons,List.length_append,List.length_cons] at more
        have cnt : extras (A :: R) = extras (A.erase x :: R) + 1 := by omega
        have lt : (A.erase x :: R).flatten.length < k := by
          rw [List.flatten_cons,List.length_append,List.length_erase_of_mem xa]
          rw [List.flatten_cons,List.length_append] at eq
          omega
        have end' : Budget.Solvable 0
            ((U.erase x).length-extras (A.erase x :: R)) (d-1-extras (A.erase x :: R)) h := by
          rw [List.length_erase_of_mem (f.head_sub xa)]
          rw [show U.length-1-extras (A.erase x :: R) = U.length-extras (A :: R) by omega,
            show d-1-extras (A.erase x :: R) = d-extras (A :: R) by omega]
          exact tail
        let S := fun Y => Valid (U.erase x) (d-1) [] Y ∧ Done (A.erase x :: R) Y
        have s : Budget.Tree 0 (h+extras (A.erase x :: R)) S :=
          ih _ lt f' (fun Y hy => hy) end' rfl
        rw [cnt,← Nat.add_assoc,Nat.add_sub_cancel]
        apply Budget.restore (a := x) s
        intro X hx
        obtain ⟨px,m⟩ := step X hx
        exact ⟨(spec X px).1.1,m,strip f xa (spec X px) m⟩
      obtain ⟨a,b,A',eqA⟩ : ∃ a b A', A = a :: b :: A' := by
        match A with
        | [] => simp at big
        | [_] => simp at big
        | a :: b :: l => exact ⟨a,b,l,rfl⟩
      have ma : a ∈ A := by simp [eqA]
      have mb : b ∈ A := by simp [eqA]
      have ab : a ≠ b := by
        have nd := f.head
        rw [eqA,List.nodup_cons] at nd
        exact fun e => nd.1 (List.mem_cons.mpr (.inl e))
      have enough : 1 ≤ h+extras (A :: R) := by
        rw [List.flatten_cons,List.length_append,List.length_cons] at card
        omega
      rw [← Nat.sub_add_cancel enough]
      refine .ask [a] (Nat.le_refl _) (.inl (by simp)) (drop b mb _ ?_) (drop a ma _ ?_)
      · intro X hx
        exact ⟨hx.1,((spec X hx.1).2.head a ma b mb ab).resolve_left
          (fun m => hx.2 ⟨a,m,List.mem_cons_self⟩)⟩
      · rintro X ⟨hx,i,ix,iq⟩
        exact ⟨hx,(List.mem_singleton.mp iq) ▸ ix⟩

#print axioms fold

end HHW.ExactPairs.Group
