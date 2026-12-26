import Budget.PairBase

/-!
# Cost of distinguishing sets one item above a family

The defective set is obtained by adjoining one item to a member of F.
We extract a list of labels K that determines one member of F by inclusion.
A test meeting some current member can mark a label, but it need not
reveal anything about the extra item. All other tests deal solely with
the extra item. We charge these two kinds of tests separately.
-/

namespace HHW.ExactPairs.Shadow

open Lower (Touch)

variable {n d h k j a b x y : Nat} {F P : List Nat → Prop} {R X : List Nat}

/-- A list K of at most h-j labels isolates a member X, in the sense
    that any member containing K must contain X. For a uniform family
    this identifies X up to permutation. -/
def Isolates (F : List Nat → Prop) (j h : Nat) : Prop :=
  ∃ K X : List Nat, F X ∧ K ⊆ X ∧ K.length+j ≤ h ∧
    ∀ Y, F Y → K ⊆ Y → X ⊆ Y

private theorem Isolates.more (s : Isolates F j h) (le : k ≤ j+1) :
    Isolates F k (h+1) := by
  obtain ⟨K,X,f,sub,l,u⟩ := s
  exact ⟨K,X,f,sub,by omega,u⟩

private theorem Isolates.mark {v : Nat}
    (s : Isolates (fun X => F X ∧ v ∈ X) j h) : Isolates F j (h+1) := by
  obtain ⟨K,X,⟨f,m⟩,sub,l,u⟩ := s
  refine ⟨v::K,X,f,List.cons_subset.mpr ⟨m,sub⟩,by simp only [List.length_cons]; omega,?_⟩
  intro Y hy ky
  obtain ⟨vy,rest⟩ := List.cons_subset.mp ky
  exact u _ ⟨hy,vy⟩ rest

theorem pair_hit : Touch [a,b] X ↔ a ∈ X ∨ b ∈ X := by
  rw [Lower.Pair.cons_touch,Lower.Pair.cons_touch]
  simp [Touch]

private theorem new_hit (ma : a ∉ X) (mb : b ∉ X) :
    Touch [a,b] (x :: X) ↔ a = x ∨ b = x := by
  simp [pair_hit,ma,mb]

private def Fixed (F P : List Nat → Prop) (x : Nat) : Prop :=
  ∀ X, F X → x ∉ X ∧ P (x :: X)

/-- Once a positive test on two otherwise good labels leaves the
    extra defective restricted to them, the same two labels work for
    every remaining member. If they are distinct, one more test is
    needed in addition to those used to isolate a member. -/
private theorem finish (t : Tree n h P) (live : ∃ X, F X)
    (left : Fixed F P x) (right : Fixed F P y) :
    Isolates F (if x = y then 0 else 1) h := by
  induction t generalizing F x y with
  | leaf one =>
    obtain ⟨X,f⟩ := live
    obtain ⟨mx,px⟩ := left X f
    have eq := (List.mem_cons.mp ((one _ _ px (right X f).2).subset (.head _))).resolve_right mx
    refine ⟨[],X,f,by simp,by simp [eq],?_⟩
    intro Y fy _ u hu
    have hit := (one _ _ px (left Y fy).2).subset (.tail _ hu)
    exact (List.mem_cons.mp hit).resolve_left (fun e => mx (e ▸ hu))
  | @ask h P a b ha hb ne no yes ihNo ihYes =>
    by_cases met : ∃ v ∈ [a,b], ∃ X, F X ∧ v ∈ X
    · obtain ⟨v,m,X,f,vx⟩ := met
      have keep : ∀ z, Fixed F P z →
          Fixed (fun Y => F Y ∧ v ∈ Y) (fun Y => P Y ∧ Touch [a,b] Y) z := by
        intro z old Y fy
        exact ⟨(old Y fy.1).1,(old Y fy.1).2,v,.tail _ fy.2,m⟩
      exact (ihYes (F := fun Y => F Y ∧ v ∈ Y) ⟨X,f,vx⟩ (keep _ left) (keep _ right)).mark
    have clear (X : List Nat) (f : F X) : a ∉ X ∧ b ∉ X :=
      ⟨fun m => met ⟨a,.head _,X,f,m⟩, fun m => met ⟨b,.tail _ (.head _),X,f,m⟩⟩
    by_cases hit : a = x ∨ b = x
    · have all : Fixed F (fun Y => P Y ∧ Touch [a,b] Y) x := by
        intro X f
        exact ⟨(left X f).1,(left X f).2,
          (new_hit (clear X f).1 (clear X f).2).mpr hit⟩
      exact (ihYes live all all).more (by split <;> omega)
    · have all : Fixed F (fun Y => P Y ∧ ¬ Touch [a,b] Y) x := by
        intro X f
        exact ⟨(left X f).1,(left X f).2,
          fun q => hit ((new_hit (clear X f).1 (clear X f).2).mp q)⟩
      exact (ihNo live all all).more (by split <;> omega)

def Open (n : Nat) (R : List Nat) (F P : List Nat → Prop) : Prop :=
  ∀ X, F X → ∀ x, x < n → x ∉ X → x ∉ R → P (x :: X)

private theorem fresh (lt : X.length < n) : ∃ x, x < n ∧ x ∉ X := by
  apply Classical.byContradiction
  intro none
  have sub : List.range n ⊆ X := by
    intro i m
    exact Classical.byContradiction (fun ni => none ⟨i,List.mem_range.mp m,ni⟩)
  have ge := List.nodup_range.length_le_of_subset sub
  rw [List.length_range] at ge
  omega

theorem not_leaf (one : ∀ X Y, P X → P Y → X.Perm Y) (fx : F X)
    (room : X.length + R.length + 2 ≤ n) (ok : Open n R F P) : False := by
  obtain ⟨i,hi,free⟩ := fresh (X := X ++ R) (n := n) (by rw [List.length_append]; omega)
  obtain ⟨j,hj,next⟩ := fresh (X := i :: X ++ R) (n := n)
    (by simp only [List.length_append,List.length_cons]; omega)
  have ix : i ∉ X := fun m => free (List.mem_append.mpr (.inl m))
  have ir : i ∉ R := fun m => free (List.mem_append.mpr (.inr m))
  have jx : j ∉ X := by intro m; simp [m] at next
  have jr : j ∉ R := by intro m; simp [m] at next
  have eq := one _ _ (ok X fx _ hi ix ir) (ok X fx _ hj jx jr)
  have ji := (List.mem_cons.mp (eq.symm.subset (.head _))).resolve_right jx
  exact next (by simp [ji])

/-- The first rungs of the adversary. R may count an item more than
    once, so k is only a guaranteed number of possible extra labels.
    Before the last positive restriction we always keep at least two. -/
theorem extract (t : Tree n h P) (live : ∃ X, F X)
    (room : ∀ X, F X → X.length + R.length + k ≤ n)
    (many : 2 ≤ k) (ok : Open n R F P) :
    Isolates F ((k+1)/2) h := by
  induction t generalizing R F k with
  | leaf one =>
    obtain ⟨X,f⟩ := live
    have := room X f
    exact False.elim (not_leaf one f (by omega) ok)
  | @ask h P a b ha hb ne no yes ihNo ihYes =>
    by_cases met : ∃ v ∈ [a,b], ∃ X, F X ∧ v ∈ X
    · obtain ⟨v,m,X,f,vx⟩ := met
      apply Isolates.mark (v := v)
      apply ihYes (R := R) ⟨X,f,vx⟩ (fun Y g => room Y g.1) many
      intro Y g z hz zy zr
      exact ⟨ok Y g.1 z hz zy zr,v,.tail _ g.2,m⟩
    have clear (X : List Nat) (f : F X) : a ∉ X ∧ b ∉ X :=
      ⟨fun m => met ⟨a,.head _,X,f,m⟩, fun m => met ⟨b,.tail _ (.head _),X,f,m⟩⟩
    have neg (S : List Nat) (two : S.length ≤ 2) (length : S.length+2 ≤ k)
        (cover : a ∈ S ++ R ∧ b ∈ S ++ R) : Isolates F ((k+1)/2) (h+1) := by
      have next : Open n (S ++ R) F (fun Y => P Y ∧ ¬ Touch [a,b] Y) := by
        intro X f v hv vx miss
        refine ⟨ok X f v hv vx (fun vr => miss (List.mem_append.mpr (.inr vr))),?_⟩
        intro pos
        rcases (new_hit (clear X f).1 (clear X f).2).mp pos with e | e
        · exact miss (e ▸ cover.1)
        · exact miss (e ▸ cover.2)
      have spare : ∀ X, F X → X.length + (S ++ R).length + (k-S.length) ≤ n := by
        intro X f
        have := room X f
        rw [List.length_append]
        omega
      have child := ihNo live spare (by omega) next
      exact child.more (by omega)
    have left (absent : a ∉ R) : Fixed F (fun Y => P Y ∧ Touch [a,b] Y) a := by
      intro X f
      exact ⟨(clear X f).1,ok X f a ha (clear X f).1 absent,
        a,.head _,.head _⟩
    have right (absent : b ∉ R) : Fixed F (fun Y => P Y ∧ Touch [a,b] Y) b := by
      intro X f
      exact ⟨(clear X f).2,ok X f b hb (clear X f).2 absent,
        b,.head _,.tail _ (.head _)⟩
    by_cases big : 4 ≤ k
    · exact neg [a,b] (by simp) (by simpa using big) (by simp)
    by_cases noA : a ∈ R
    · by_cases noB : b ∈ R
      · exact neg [] (by simp) (by simpa using many) (by simp [noA,noB])
      by_cases three : k = 3
      · exact neg [b] (by simp) (by simp [three]) (by simp [noA])
      exact (finish yes live (right noB) (right noB)).more (by simp; omega)
    by_cases noB : b ∈ R
    · by_cases three : k = 3
      · exact neg [a] (by simp) (by simp [three]) (by simp [noB])
      exact (finish yes live (left noA) (left noA)).more (by simp; omega)
    exact (finish yes live (left noA) (right noB)).more (by simp [ne]; omega)

#print axioms extract

end HHW.ExactPairs.Shadow
