import Clique.Base

/-!
A condition on the compressed family that survives every query away from x.
It is useful even for families that are not upward closed or uniform.
-/

namespace HHW.Clique

open Lower

variable {x : Nat} {X Y Z q N : List Nat} {P : List Nat → Prop} {R : List (List Nat)}

/-- An alternative to X and Y that is consistent with every outside test
    on which they agree. -/
def Between (x : Nat) (X Y Z : List Nat) : Prop :=
  Z ⊆ X ++ Y ∧ (X.erase x ⊆ Z ∨ Y.erase x ⊆ Z)

/-- For two distinct defective sets containing x, an alternative omitting x
    exists between them. For sets of equal size the alternative replaces x
    in just one of the two sets by a label from the other. -/
def Exchange (x : Nat) (P : List Nat → Prop) : Prop :=
  ∀ X Y, P X → P Y → x ∈ X → x ∈ Y → ¬ X.Perm Y →
    ∃ Z, P Z ∧ x ∉ Z ∧ Between x X Y Z

/-- A family after negative tests on N and positive tests on each pool in R. -/
def Residual (P : List Nat → Prop) (N : List Nat) (R : List (List Nat)) (X : List Nat) : Prop :=
  P X ∧ ¬ Touch N X ∧ ∀ q ∈ R, Touch q X

theorem Between.miss (b : Between x X Y Z) (nx : ¬ Touch q X) (ny : ¬ Touch q Y) :
    ¬ Touch q Z := by
  rintro ⟨i, iz, iq⟩
  rcases List.mem_append.mp (b.1 iz) with ix | iy
  · exact nx ⟨i, ix, iq⟩
  · exact ny ⟨i, iy, iq⟩

theorem Between.hit (b : Between x X Y Z) (out : x ∉ q) (tx : Touch q X) (ty : Touch q Y) :
    Touch q Z := by
  have push : ∀ W : List Nat, W.erase x ⊆ Z → Touch q W → Touch q Z := by
    rintro W sub ⟨i, iw, iq⟩
    have ne : i ≠ x := fun e => out (e ▸ iq)
    exact ⟨i, sub ((List.mem_erase_of_ne ne).mpr iw), iq⟩
  exact b.2.elim (fun sub => push X sub tx) (fun sub => push Y sub ty)

theorem Exchange.no (e : Exchange x P) (q : List Nat) :
    Exchange x (fun X => P X ∧ ¬ Touch q X) := by
  intro X Y hx hy ix iy ne
  obtain ⟨Z, hz, az, b⟩ := e X Y hx.1 hy.1 ix iy ne
  exact ⟨Z, ⟨hz, b.miss hx.2 hy.2⟩, az, b⟩

theorem Exchange.yes (e : Exchange x P) (out : x ∉ q) :
    Exchange x (fun X => P X ∧ Touch q X) := by
  intro X Y hx hy ix iy ne
  obtain ⟨Z, hz, az, b⟩ := e X Y hx.1 hy.1 ix iy ne
  exact ⟨Z, ⟨hz, b.hit out hx.2 hy.2⟩, az, b⟩

theorem Exchange.residual (e : Exchange x P) (out : ∀ q ∈ R, x ∉ q) :
    Exchange x (Residual P N R) := by
  intro X Y hx hy ix iy ne
  obtain ⟨Z, hz, az, b⟩ := e X Y hx.1 hy.1 ix iy ne
  exact ⟨Z, ⟨hz, b.miss hx.2.1 hy.2.1,
    fun q hq => b.hit (out q hq) (hx.2.2 q hq) (hy.2.2 q hq)⟩, az, b⟩

theorem Exchange.unique (e : Exchange x P) (all : ∀ X, P X → x ∈ X)
    (hx : P X) (hy : P Y) : X.Perm Y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨Z, hz, out, _⟩ := e X Y hx hy (all X hx) (all Y hy) ne
  exact out (all Z hz)

/-- The stronger one-sided rule of positive-pair compression implies
    the exchange condition. -/
theorem exchange_of_closed (closed : Pair.Closed x P) (nd : ∀ X, P X → X.Nodup) :
    Exchange x P := by
  intro X Y px py ix iy ne
  have from_right : ∀ A B : List Nat, P A → P B → x ∈ A → ¬ B ⊆ A →
      ∃ Z, P Z ∧ x ∉ Z ∧ Z ⊆ A ++ B ∧ A.erase x ⊆ Z := by
    intro A B pa pb xa diff
    obtain ⟨j, jb, out⟩ : ∃ j ∈ B, j ∉ A := by
      apply Classical.byContradiction
      intro none
      apply diff
      intro j jb
      exact Classical.byContradiction (fun ja => none ⟨j, jb, ja⟩)
    refine ⟨j :: A.erase x, closed A B _ j pa pb (List.perm_cons_erase xa) jb out, ?_, ?_,
      List.subset_cons_self _ _⟩
    · intro m
      rcases List.mem_cons.mp m with e | h
      · exact out (e ▸ xa)
      · exact (nd A pa).not_mem_erase h
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | im
      · exact List.mem_append.mpr (.inr jb)
      · exact List.mem_append.mpr (.inl (List.erase_subset im))
  by_cases sub : Y ⊆ X
  · have nsub : ¬ X ⊆ Y := fun sub' => ne ((List.perm_ext_iff_of_nodup
      (nd X px) (nd Y py)).mpr (fun _ => ⟨fun m => sub' m, fun m => sub m⟩))
    obtain ⟨Z, pz, zx, small, big⟩ := from_right Y X py px iy nsub
    exact ⟨Z, pz, zx, small.trans List.perm_append_comm.subset, .inr big⟩
  · obtain ⟨Z, pz, zx, small, big⟩ := from_right X Y px py ix sub
    exact ⟨Z, pz, zx, small, .inl big⟩

end HHW.Clique
