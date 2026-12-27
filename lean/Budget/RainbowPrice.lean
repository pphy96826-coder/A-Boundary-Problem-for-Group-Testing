import Std

/-!
# Lower bounds for uniqueness by deletion

An admissible family contains a nonempty subfamily on which isolating
any one member by deletions has the indicated cost. Such lower bounds
are additive on products with disjoint supports.
-/

namespace HHW.ExactPairs.Rainbow

abbrev Labels := List Nat
abbrev Groups := List Labels

def Avoid (X Y : Labels) := ∀ z ∈ X, z ∉ Y

def Rich (P : Labels → Prop) (k : Nat) :=
  ∃ F : Labels → Prop, (∃ X, F X) ∧ (∀ X, F X → P X) ∧
    ∀ K X, F X → Avoid X K → (∀ Y, F Y → Avoid Y K → Y ⊆ X) → k ≤ K.length

variable {X Y Z U V W H D : Labels} {A B : Groups}
  {P Q R : Labels → Prop} {h k : Nat}

theorem Avoid.symm (s : Avoid X Y) : Avoid Y X :=
  fun a ay ax => s a ax ay

theorem Avoid.subset (s : Avoid X Y) (p : U ⊆ X) (q : V ⊆ Y) : Avoid U V :=
  fun a au av => s a (p au) (q av)

theorem Avoid.join (s : Avoid X Z) (t : Avoid Y Z) : Avoid (X++Y) Z := by
  intro a m
  exact (List.mem_append.mp m).elim (s a) (t a)

theorem Avoid.nd (s : Avoid X Y) (nx : X.Nodup) (ny : Y.Nodup) :
    (X++Y).Nodup :=
  List.nodup_append.mpr ⟨nx,ny,fun a ax _b by' eq => s a ax (eq.symm ▸ by')⟩

theorem nodup_split (n : (X++Y).Nodup) : X.Nodup ∧ Y.Nodup ∧ Avoid X Y := by
  obtain ⟨x,y,d⟩ := List.nodup_append.mp n
  exact ⟨x,y,fun a ax ay => d a ax a ay rfl⟩

theorem Rich.relax (a : Rich P h) (le : k ≤ h) (imp : ∀ X, P X → Q X) : Rich Q k := by
  obtain ⟨F,live,f,cost⟩ := a
  exact ⟨F,live,fun X x => imp X (f X x),fun K X x avoid iso =>
    Nat.le_trans le (cost K X x avoid iso)⟩

theorem Rich.single (hx : P X) : Rich P 0 :=
  ⟨fun Y => Y=X,⟨X,rfl⟩,fun _ e => e.symm ▸ hx,fun _ _ _ _ _ => Nat.zero_le _⟩

theorem Rich.product (a : Rich P h) (b : Rich Q k)
    (left : ∀ X, P X → X ⊆ U) (right : ∀ Y, Q Y → Avoid Y U)
    (pair : ∀ X Y, P X → Q Y → R (X++Y)) : Rich R (h+k) := by
  obtain ⟨F,⟨X0,f0⟩,f,costF⟩ := a
  obtain ⟨G,⟨Y0,g0⟩,g,costG⟩ := b
  let T := fun Z => ∃ X Y, F X ∧ G Y ∧ Z = X++Y
  refine ⟨T,⟨X0++Y0,X0,Y0,f0,g0,rfl⟩,?_,?_⟩
  · rintro _ ⟨X,Y,x,y,rfl⟩
    exact pair X Y (f _ x) (g _ y)
  rintro K _ ⟨X,Y,x,y,rfl⟩ ok iso
  let l := K.filter (fun z => decide (z ∈ U))
  let r := K.filter (fun z => !decide (z ∈ U))
  have length : l.length+r.length=K.length := by
    have v := (List.filter_append_perm (fun z => decide (z ∈ U)) K).length_eq
    rwa [List.length_append] at v
  have xl : Avoid X K := fun i m => ok i (List.mem_append_left _ m)
  have yr : Avoid Y K := fun i m => ok i (List.mem_append_right _ m)
  have lf := costF l X x (xl.subset (List.Subset.refl _) (List.filter_sublist ..).subset)
  have rg := costG r Y y (yr.subset (List.Subset.refl _) (List.filter_sublist ..).subset)
  have lo : h ≤ l.length := by
    apply lf
    intro Z z az
    have free : Avoid Z K := fun i m ik => az i m
      (List.mem_filter.mpr ⟨ik,decide_eq_true (left _ (f _ z) m)⟩)
    have sub := iso (Z++Y) ⟨Z,Y,z,y,rfl⟩ (free.join yr)
    intro i iz
    exact (List.mem_append.mp (sub (List.mem_append_left _ iz))).resolve_right
      (fun q => right _ (g _ y) i q (left _ (f _ z) iz))
  have hi : k ≤ r.length := by
    apply rg
    intro Z z az
    have free : Avoid Z K := fun i m ik => az i m
      (List.mem_filter.mpr ⟨ik,by simp [right _ (g _ z) i m]⟩)
    have sub := iso (X++Z) ⟨X,Z,x,z,rfl⟩ (xl.join free)
    intro i iz
    exact (List.mem_append.mp (sub (List.mem_append_right _ iz))).resolve_left
      (fun p => right _ (g _ z) i iz (left _ (f _ x) p))
  omega

def One (H X : Labels) := ∃ x ∈ H, X=[x]

theorem choices (nd : H.Nodup) (ne : H ≠ []) : Rich (One H) (H.length-1) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil H ne
  refine ⟨One H,⟨[x],x,hx,rfl⟩,fun _ f => f,?_⟩
  rintro K _ ⟨i,mi,rfl⟩ _ iso
  have sub : H.erase i ⊆ K := by
    intro y m
    obtain ⟨ne,mh⟩ := nd.mem_erase_iff.mp m
    apply Classical.byContradiction
    intro yk
    have iy : y ∈ [i] := iso [y] ⟨y,mh,rfl⟩ (by simpa [Avoid] using yk) (.head _)
    exact ne (by simpa using iy)
  have e := (nd.erase i).length_le_of_subset sub
  rwa [List.length_erase_of_mem mi] at e

def AtMost (H X : Labels) :=
  ∀ y ∈ H, y ∈ X → ∀ z ∈ H, z ∈ X → z=y

def Picks (A : Groups) (X : Labels) :=
  X.Nodup ∧ X ⊆ A.flatten ∧ X.length=A.length ∧ ∀ H ∈ A, AtMost H X

def weight (A : Groups) := (A.map (fun H => H.length-1)).sum

theorem group_mem {z : Nat} (h : H ∈ A) (m : z ∈ H) : z ∈ A.flatten :=
  List.mem_flatten.mpr ⟨H,h,m⟩

theorem picks (nd : A.flatten.Nodup) (live : ∀ H ∈ A, 2 ≤ H.length) :
    Rich (Picks A) (weight A) := by
  induction A with
  | nil => exact Rich.single (X:=[]) (by simp [Picks])
  | cons H A ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨nh,na,sep⟩ := nodup_split nd
    have len := live H (.head _)
    have tail := ih na (fun D m => live _ (.tail _ m))
    have first := choices nh (List.length_pos_iff.mp (by omega))
    change Rich _ ((H.length-1)+weight A)
    refine first.product tail (U:=H) ?_ (fun Y y => sep.symm.subset y.2.1
      (List.Subset.refl _)) ?_
    · rintro _ ⟨x,m,rfl⟩
      simpa using m
    rintro _ Y ⟨x,m,rfl⟩ ⟨ny,sub,len,each⟩
    have xy : x ∉ Y := fun y => sep _ m (sub y)
    refine ⟨by simpa using List.nodup_cons.mpr ⟨xy,ny⟩,?_,by simp [len],?_⟩
    · intro z mz
      rw [List.flatten_cons]
      rcases List.mem_append.mp mz with xl | yl
      · have zz : z=x := by simpa using xl
        exact List.mem_append_left _ (zz.symm ▸ m)
      exact List.mem_append_right _ (sub yl)
    intro D md u mu ux v mv vx
    rcases List.mem_cons.mp md with rfl | da
    · have ux' := (List.mem_append.mp ux).resolve_right (fun w => sep u mu (sub w))
      have vx' := (List.mem_append.mp vx).resolve_right (fun w => sep v mv (sub w))
      simp at ux' vx'
      exact vx'.trans ux'.symm
    have miss (z : Nat) (zh : z ∈ D) (inX : z ∈ [x]++Y) : z ∈ Y := by
      rcases List.mem_append.mp inX with eq | w
      · have ze : z=x := by simpa using eq
        exact False.elim (sep _ m (ze ▸ group_mem da zh))
      exact w
    exact each _ da _ mu (miss _ mu ux) _ mv (miss _ mv vx)

theorem weight_ge (live : ∀ H ∈ A, 2 ≤ H.length) : A.length ≤ weight A := by
  induction A with
  | nil => simp [weight]
  | cons H A ih =>
    have h := live H (.head _)
    have t := ih (fun D m => live _ (.tail _ m))
    change A.length+1 ≤ (H.length-1)+weight A
    omega

end HHW.ExactPairs.Rainbow
