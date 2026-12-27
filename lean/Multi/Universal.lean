import Multi.Third

/-!
Hereditary simultaneous addition is equivalent to the third-candidate
criterion. The testing version only needs two unit prices, positive
pools of size at most two, and a single aggregate negative pool.
-/

namespace HHW.Clique.Multi

open Lower

variable {x y a : Nat} {U X Y Z q N : List Nat} {R : List (List Nat)}
  {B : Nat → Prop} {P : List Nat → Prop} {w : Nat → Nat}

/-- Every label tested in this history has price zero. -/
def Outside (U : List Nat) (w : Nat → Nat) (N : List Nat) (R : List (List Nat)) : Prop :=
  (∀ i ∈ N, i ∈ U ∧ w i = 0) ∧ ∀ p ∈ R, ∀ i ∈ p, i ∈ U ∧ w i = 0

/-- For every allowed price vector, addition holds after every outside
    transcript retaining at least two distinct inputs. -/
def UniversalOn (U : List Nat) (B : Nat → Prop) (P : List Nat → Prop) : Prop :=
  ∀ w, (∀ i ∈ U, 0 < w i → B i) → ∀ N R, Outside U w N R →
    Ambiguous (Residual P N R) → Additive U w (Residual P N R)

def pairPrice (x y i : Nat) : Nat := if i = x ∨ i = y then 1 else 0

/-- Even just failing to fit in the price budget alone suffices,
    using only unit prices on at most two allowed labels. -/
def TestPairs (U : List Nat) (B : Nat → Prop) (P : List Nat → Prop) : Prop :=
  ∀ x y, B x → B y → ∀ N R, Outside U (pairPrice x y) N R →
    (∀ q ∈ R, q.length ≤ 2) → Ambiguous (Residual P N R) →
    ¬ Priced U (pairPrice x y) (total (pairPrice x y) U) [] (Residual P N R)

theorem Third.universal (c : Third B P) : UniversalOn U B P := by
  intro w supp N R out amb
  have t := c.restrict (B' := fun i => i ∈ U ∧ 0 < w i) (N := N) (R := R)
    (fun i m => supp i m.1 m.2)
    (fun i m q qm iq => Nat.ne_of_gt m.2 (out.2 q qm i iq).2)
  exact t.additive (fun _ iu ip => ⟨iu,ip⟩) amb

theorem UniversalOn.test (u : UniversalOn U B P) : TestPairs U B P := by
  intro x y bx by' N R out _ amb t
  have supp : ∀ i ∈ U, 0 < pairPrice x y i → B i := by
    intro i _ pos
    unfold pairPrice at pos
    split at pos
    · rename_i h
      rcases h with rfl | rfl
      · exact bx
      · exact by'
    · omega
  have tr := ((u _ supp N R out amb _).mp t).2
  rw [Nat.sub_self] at tr
  obtain ⟨X,Y,hx,hy,ne⟩ := amb
  exact ne (Pair.zero_unique tr hx hy)

private def neg (U X Y : List Nat) : List Nat :=
  U.filter (fun i => decide (i ∉ X ++ Y))

private def cross (x y : Nat) (X Y : List Nat) : List (List Nat) :=
  (visible x y X).flatMap (fun i => (visible x y Y).map (fun j => [i,j]))

private theorem mem_cross :
    q ∈ cross x y X Y ↔ ∃ i ∈ visible x y X, ∃ j ∈ visible x y Y, [i,j] = q := by
  simp [cross]

private theorem outside_cross (sx : X ⊆ U) (sy : Y ⊆ U) (ix : x ∈ X) (iy : y ∈ Y) :
    Outside U (pairPrice x y) (neg U X Y) (cross x y X Y) := by
  constructor
  · intro i im
    obtain ⟨iu,out⟩ := List.mem_filter.mp im
    refine ⟨iu,if_neg ?_⟩
    rintro (rfl | rfl)
    · exact of_decide_eq_true out (List.mem_append.mpr (.inl ix))
    · exact of_decide_eq_true out (List.mem_append.mpr (.inr iy))
  · intro q qm a aq
    obtain ⟨i,im,j,jm,rfl⟩ := mem_cross.mp qm
    obtain ⟨iX,i₁,i₂⟩ := mem_visible.mp im
    obtain ⟨jY,j₁,j₂⟩ := mem_visible.mp jm
    rcases List.mem_cons.mp aq with rfl | m
    · exact ⟨sx iX,if_neg (fun e => e.elim i₁ i₂)⟩
    · rw [List.mem_singleton.mp m]
      exact ⟨sy jY,if_neg (fun e => e.elim j₁ j₂)⟩

private theorem survives (pz : P Z) (sub : Z ⊆ X ++ Y)
    (side : visible x y X ⊆ Z ∨ visible x y Y ⊆ Z) :
    Residual P (neg U X Y) (cross x y X Y) Z := by
  refine ⟨pz,?_,?_⟩
  · rintro ⟨i,iz,im⟩
    exact of_decide_eq_true (List.mem_filter.mp im).2 (sub iz)
  · intro q qm
    obtain ⟨i,im,j,jm,rfl⟩ := mem_cross.mp qm
    rcases side with l | r
    · exact ⟨i,l im,.head _⟩
    · exact ⟨j,r jm,.tail _ (.head _)⟩

private theorem alternative_of_survives (sub : Z ⊆ U)
    (rz : Residual P (neg U X Y) (cross x y X Y) Z)
    (nx : ¬ Z.Perm X) (ny : ¬ Z.Perm Y) : Alternative x y X Y Z := by
  refine ⟨nx,ny,?_,?_⟩
  · intro i iz
    apply Classical.byContradiction
    intro out
    exact rz.2.1 ⟨i,iz,List.mem_filter.mpr ⟨sub iz,decide_eq_true out⟩⟩
  · by_cases sx : visible x y X ⊆ Z
    · exact .inl sx
    have missing : ∃ i ∈ visible x y X, i ∉ Z := by
      apply Classical.byContradiction
      intro none
      exact sx (fun i im => Classical.byContradiction (fun m => none ⟨i,im,m⟩))
    obtain ⟨i,im,iz⟩ := missing
    right
    intro j jm
    obtain ⟨k,kz,kq⟩ := rz.2.2 [i,j] (mem_cross.mpr ⟨i,im,j,jm,rfl⟩)
    rcases List.mem_cons.mp kq with rfl | m
    · exact False.elim (iz kz)
    · exact (List.mem_singleton.mp m) ▸ kz

private theorem fits_pair (sx : X ⊆ U) (sy : Y ⊆ U) (ix : x ∈ X) (iy : y ∈ Y)
    (ay : a ∈ Y) (ax : a ∉ X) (nx : a ≠ x) (ny : a ≠ y)
    (only : ∀ Z, P Z → Z.Perm X ∨ Z.Perm Y) :
    Priced U (pairPrice x y) (total (pairPrice x y) U) [] P := by
  let w := pairPrice x y
  have wx : w x = 1 := if_pos (.inl rfl)
  have wy : w y = 1 := if_pos (.inr rfl)
  have ox : x ∉ [a] := fun m => nx (List.mem_singleton.mp m).symm
  have oy : y ∉ [a] := fun m => ny (List.mem_singleton.mp m).symm
  have positive := missed_discount (w := w) (sx ix) ix ox
  have left (Z) (hz : P Z ∧ ¬ Touch [a] Z) : Z.Perm X := by
    rcases only Z hz.1 with h | h
    · exact h
    · exact False.elim (hz.2 ⟨a,h.mem_iff.mpr ay,.head _⟩)
  have right (Z) (hz : P Z ∧ Touch [a] Z) : Z.Perm Y := by
    rcases only Z hz.1 with h | h
    · obtain ⟨i,iz,im⟩ := hz.2
      exact False.elim (ax ((List.mem_singleton.mp im) ▸ (h.mem_iff.mp iz)))
    · exact h
  change Priced U w (total w U) [] P
  rw [show total w U = (total w U-1)+1 by omega]
  refine .ask [a] (.leaf (fun Z W hz hw => (left Z hz).trans (left W hw).symm) ?_)
    (.leaf (fun Z W hz hw => (right Z hz).trans (right W hw).symm) ?_)
  · intro Z hz
    have := missed_discount (w := w) (sx ix) ((left Z hz).mem_iff.mpr ix) ox
    change bill w [a] Z U ≤ total w U-1
    omega
  · intro Z hz
    have := missed_discount (w := w) (sy iy) ((right Z hz).mem_iff.mpr iy) oy
    change bill w [a] Z U ≤ total w U-1
    omega

theorem TestPairs.third (test : TestPairs U B P) (sub : ∀ X, P X → X ⊆ U) :
    Third B P := by
  intro X Y px py x ix bx y iy by' a ay ax nx ny
  have sx := sub X px
  have sy := sub Y py
  have out := outside_cross sx sy ix iy
  have small : ∀ q ∈ cross x y X Y, q.length ≤ 2 := by
    intro q qm
    obtain ⟨_,_,_,_,rfl⟩ := mem_cross.mp qm
    exact Nat.le_refl _
  have amb : Ambiguous (Residual P (neg U X Y) (cross x y X Y)) := by
    refine ⟨X,Y,survives px ?_ (.inl ?_),survives py ?_ (.inr ?_),
      fun e => ax (e.mem_iff.mpr ay)⟩
    · exact fun _ m => List.mem_append.mpr (.inl m)
    · exact fun _ m => (mem_visible.mp m).1
    · exact fun _ m => List.mem_append.mpr (.inr m)
    · exact fun _ m => (mem_visible.mp m).1
  apply Classical.byContradiction
  intro none
  apply test x y bx by' _ _ out small amb
  apply fits_pair sx sy ix iy ay ax nx ny
  intro Z rz
  by_cases xz : Z.Perm X
  · exact .inl xz
  by_cases yz : Z.Perm Y
  · exact .inr yz
  exact False.elim (none ⟨Z,rz.1,alternative_of_survives (sub Z rz.1) rz xz yz⟩)

theorem universal_on_iff (sub : ∀ X, P X → X ⊆ U) :
    UniversalOn U B P ↔ Third B P :=
  ⟨fun u => u.test.third sub,fun c => c.universal⟩

theorem test_pairs_iff (sub : ∀ X, P X → X ⊆ U) :
    TestPairs U B P ↔ UniversalOn U B P :=
  ⟨fun t => (t.third sub).universal,UniversalOn.test⟩

/-- Transfer from weighted paths to genuine physical tests. -/
theorem Third.expand {K : Nat → List Nat} (c : Third B P) (l : Layout U K w)
    (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ U) (supp : ∀ i ∈ U, 0 < w i → B i)
    (out : Outside U w N R) (amb : Ambiguous (Residual P N R)) (h : Nat) :
    Tree h (Expanded U K (Residual P N R)) ↔
      total w U ≤ h ∧ Tree (h-total w U) (Residual P N R) :=
  (expansion_iff l (fun X hx => inputs X hx.1)).trans (c.universal w supp N R out amb h)

#print axioms universal_on_iff
#print axioms test_pairs_iff
#print axioms Third.expand

end HHW.Clique.Multi
