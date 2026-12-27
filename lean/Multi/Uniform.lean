import Multi.Universal
import Clique.Classification

/-!
For a uniform family, hereditary addition at all labels simultaneously
forces a single complete layer on its support.
-/

namespace HHW.Clique.Multi

variable {d x y a : Nat} {U X Y Z : List Nat} {P : List Nat → Prop}
  {B : Nat → Prop}

/-- Every d-set on the support occurs. The support consists exactly of
    the labels occurring in at least one candidate. -/
def FullLayer (d : Nat) (P : List Nat → Prop) : Prop :=
  ∀ X, P X ↔ X.Nodup ∧ X.length = d ∧ ∀ i ∈ X, ∃ Y, P Y ∧ i ∈ Y

theorem Third.exchange (c : Third B P) (u : Uniform d P) (bx : B x) : Exchange x P := by
  intro X Y px py ix iy ne
  obtain ⟨nx,lx⟩ := u X px
  obtain ⟨ny,ly⟩ := u Y py
  obtain ⟨a,ay,ax⟩ := outside_of_ne ny nx (ly.trans lx.symm) (fun e => ne e.symm)
  have diff : a ≠ x := fun e => ax (e.symm ▸ ix)
  obtain ⟨Z,pz,zx,zy,sub,side⟩ := c X Y px py x ix bx x iy bx a ay ax diff diff
  obtain ⟨nz,lz⟩ := u Z pz
  have move (W : List Nat) (nd : W.Nodup) (len : W.length = d) (neq : ¬ Z.Perm W)
      (incl : visible x x W ⊆ Z) : x ∉ Z ∧ W.erase x ⊆ Z := by
    constructor
    · intro xz
      apply neq
      apply List.Perm.symm
      apply perm_of_contained nd nz (len.trans lz.symm)
      intro i iw
      by_cases eq : i = x
      · exact eq.symm ▸ xz
      · exact incl (mem_visible.mpr ⟨iw,eq,eq⟩)
    · intro i im
      obtain ⟨diff,iw⟩ := nd.mem_erase_iff.mp im
      exact incl (mem_visible.mpr ⟨iw,diff,diff⟩)
  rcases side with l | r
  · obtain ⟨out,big⟩ := move X nx lx zx l
    exact ⟨Z,pz,out,sub,.inl big⟩
  · obtain ⟨out,big⟩ := move Y ny ly zy r
    exact ⟨Z,pz,out,sub,.inr big⟩

private theorem Third.available (c : Third (fun _ => True) P) (u : Uniform d P)
    (inv : Invariant P) (px : P X) (py : P Y) (jy : y ∈ Y) : Available P X y := by
  let e : ∀ i, Exchange i P := fun _ => c.exchange u trivial
  obtain ⟨nx,lx⟩ := u X px
  obtain ⟨ny,ly⟩ := u Y py
  by_cases common : ∃ k ∈ X, k ∈ Y
  · obtain ⟨k,kx,ky⟩ := common
    exact (intersecting_available u inv e px py kx ky y).mpr (.inl jy)
  have disj : ∀ j ∈ Y, j ∉ X := fun j jm jx => common ⟨j,jx,jm⟩
  by_cases more : ∃ a ∈ Y, a ≠ y
  · obtain ⟨a,ay,diff⟩ := more
    have pos : 0 < X.length := by
      rw [lx,← ly]
      exact List.length_pos_of_mem jy
    obtain ⟨x,ix⟩ := List.exists_mem_of_ne_nil X (List.length_pos_iff.mp pos)
    obtain ⟨Z,pz,zx,zy,sub,_⟩ := c X Y px py x ix trivial y jy trivial a ay (disj a ay)
      (fun eq => disj a ay (eq.symm ▸ ix)) diff
    obtain ⟨nz,lz⟩ := u Z pz
    obtain ⟨i,iz,iy⟩ := outside_of_ne nz ny (lz.trans ly.symm) zy
    obtain ⟨j,jz,jx⟩ := outside_of_ne nz nx (lz.trans lx.symm) zx
    have ix := (List.mem_append.mp (sub iz)).resolve_right iy
    have jy' := (List.mem_append.mp (sub jz)).resolve_left jx
    have av := (intersecting_available u inv e pz py jz jy' y).mpr (.inl jy)
    exact (intersecting_available u inv e px pz ix iz y).mpr av
  · right
    intro i ix
    obtain ⟨nd,len⟩ := replaced u px ix (disj y jy)
    apply inv Y _ py
    apply perm_of_contained ny nd (ly.trans len.symm)
    intro j jm
    have eq : j = y := Classical.byContradiction (fun ne => more ⟨j,jm,ne⟩)
    exact eq.symm ▸ List.mem_cons_self

theorem Third.full_layer (c : Third (fun _ => True) P) (pos : 1 ≤ d)
    (u : Uniform d P) (inv : Invariant P) : FullLayer d P := by
  intro Y
  constructor
  · intro py
    exact ⟨(u Y py).1,(u Y py).2,fun _ m => ⟨Y,py,m⟩⟩
  · rintro ⟨ny,ly,all⟩
    obtain ⟨i,iy⟩ := List.exists_mem_of_ne_nil Y
      (List.length_pos_iff.mp (show 0 < Y.length by omega))
    obtain ⟨X,px,_⟩ := all i iy
    apply fill_available u inv (fun _ => c.exchange u trivial) px ny ly
    intro j jy
    obtain ⟨Z,pz,jz⟩ := all j jy
    exact c.available u inv px pz jz

theorem FullLayer.third (f : FullLayer d P) : Third B P := by
  intro X Y px py x ix _ y iy _ a ay ax _ neq
  have u : Uniform d P := fun W pw => ⟨((f W).mp pw).1,((f W).mp pw).2.1⟩
  have pick : ∃ i ∈ X, (i = x ∨ i = y) ∧ (y ∈ X → i = y) := by
    by_cases yx : y ∈ X
    · exact ⟨y,yx,.inr rfl,fun _ => rfl⟩
    · exact ⟨x,ix,.inl rfl,fun m => False.elim (yx m)⟩
  obtain ⟨i,im,side,keep⟩ := pick
  obtain ⟨nd,len⟩ := replaced u px im ax
  have sub : a :: X.erase i ⊆ X ++ Y := by
    intro j jm
    rcases List.mem_cons.mp jm with rfl | m
    · exact List.mem_append.mpr (.inr ay)
    · exact List.mem_append.mpr (.inl (List.erase_subset m))
  refine ⟨a :: X.erase i,(f _).mpr ⟨nd,len,?_⟩,?_,?_,sub,.inl ?_⟩
  · intro j jm
    rcases List.mem_append.mp (sub jm) with m | m
    · exact ⟨X,px,m⟩
    · exact ⟨Y,py,m⟩
  · exact fun e => ax (e.mem_iff.mp (.head _))
  · intro e
    rcases List.mem_cons.mp (e.mem_iff.mpr iy) with ya | m
    · exact neq ya.symm
    · obtain ⟨ne,yx⟩ := (u X px).1.mem_erase_iff.mp m
      exact ne (keep yx).symm
  · intro j jm
    obtain ⟨jx,nx,ny⟩ := mem_visible.mp jm
    have diff : j ≠ i := fun eq => side.elim (fun a => nx (eq.trans a))
      (fun a => ny (eq.trans a))
    exact .tail _ ((List.mem_erase_of_ne diff).mpr jx)

/-- Universal addition at all labels at once characterizes one complete
    uniform layer, including labels absent from every defective set. -/
theorem universal_full_iff (pos : 1 ≤ d) (u : Uniform d P) (inv : Invariant P)
    (sub : ∀ X, P X → X ⊆ U) :
    UniversalOn U (fun _ => True) P ↔ FullLayer d P :=
  (universal_on_iff sub).trans
    ⟨fun c => c.full_layer pos u inv,fun f => f.third⟩

#print axioms Third.exchange
#print axioms Third.full_layer
#print axioms FullLayer.third
#print axioms universal_full_iff

end HHW.Clique.Multi
