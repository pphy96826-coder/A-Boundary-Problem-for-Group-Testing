import Budget.RainbowTree
import Budget.RainbowPrice

/-!
# Families associated with a colored cut

A vertex y of a color class has one or two actual neighbors N y.
In the one-neighbor case add an artificial edge endpoint at a fixed
label x for the colored-tree argument. Admissible choices use the actual
neighbors only.
-/

namespace HHW.ExactPairs.Rainbow

abbrev Neighbors := Nat → Labels

def Edges (x : Nat) (N : Neighbors) (H : Labels) (u v : Nat) :=
  ∃ y ∈ H, N y = [u,v] ∨ (N y = [v] ∧ u=x)

def priv (N : Neighbors) (H : Labels) :=
  H.filter (fun y => decide ((N y).length=1))

def count (N : Neighbors) (A : Groups) := (priv N A.flatten).length

def Shared (N : Neighbors) (H : Labels) :=
  ∃ u, ∀ y ∈ H, u ∈ N y

/-- Locally valid sets consist of retained labels and replacement
    vertices. Every chosen replacement uses at most one position of
    its color and avoids all its actual neighbors. -/
def Fits (N : Neighbors) (L : Labels) (A : Groups) (X : Labels) :=
  X.Nodup ∧ X ⊆ L++A.flatten ∧ X.length=L.length ∧
    ∀ H ∈ A, AtMost H X ∧
      ∀ y ∈ H, y ∈ X → N y ⊆ L ∧ Avoid (N y) X

structure Data (N : Neighbors) (L : Labels) (A : Groups) : Prop where
  clean : (L++A.flatten).Nodup
  many : ∀ H ∈ A, 2 ≤ H.length
  shape : ∀ y ∈ A.flatten, (∃ u, N y=[u]) ∨ ∃ u v, N y=[u,v]

variable {N : Neighbors} {x y z : Nat} {H D V L M X Y : Labels}
  {A B C : Groups}

theorem mem_priv : y ∈ priv N H ↔ y ∈ H ∧ ∃ u, N y=[u] := by
  simp [priv,List.length_eq_one_iff]

theorem Data.split (s : Data N L C) (p : L.Perm (M++V)) (q : C.Perm (A++B)) :
    Data N M A ∧ Data N V B ∧ Avoid (M++A.flatten) (V++B.flatten) := by
  have nd := (p.append q.flatten).nodup s.clean
  rw [List.flatten_append] at nd
  obtain ⟨nmv,nab,d⟩ := nodup_split nd
  obtain ⟨nm,nv,mv⟩ := nodup_split nmv
  obtain ⟨na,nb,ab⟩ := nodup_split nab
  have ma : Avoid M A.flatten := fun u i j =>
    d _ (List.mem_append_left _ i) (List.mem_append_left _ j)
  have vb : Avoid V B.flatten := fun u i j =>
    d _ (List.mem_append_right _ i) (List.mem_append_right _ j)
  have sub : A.flatten++B.flatten ⊆ C.flatten := by
    rw [←List.flatten_append]
    exact q.flatten.symm.subset
  refine ⟨⟨ma.nd nm na,fun _ m => s.many _ (q.symm.subset (List.mem_append_left _ m)),
    fun _ m => s.shape _ (sub (List.mem_append_left _ m))⟩,
    ⟨vb.nd nv nb,fun _ m => s.many _ (q.symm.subset (List.mem_append_right _ m)),
    fun _ m => s.shape _ (sub (List.mem_append_right _ m))⟩,?_⟩
  intro i hi hj
  rcases List.mem_append.mp hi with im | ia <;> rcases List.mem_append.mp hj with iv | ib
  · exact mv i im iv
  · exact d i (List.mem_append_left _ im) (List.mem_append_right _ ib)
  · exact d i (List.mem_append_right _ iv) (List.mem_append_left _ ia)
  exact ab i ia ib

theorem Fits.combine (p : L.Perm (M++V)) (q : C.Perm (A++B))
    (sep : Avoid (M++A.flatten) (V++B.flatten))
    (a : Fits N M A X) (b : Fits N V B Y) : Fits N L C (X++Y) := by
  obtain ⟨nx,sx,lx,ax⟩ := a
  obtain ⟨ny,sy,ly,by'⟩ := b
  have len := p.length_eq
  rw [List.length_append] at len
  refine ⟨(sep.subset sx sy).nd nx ny,?_,by rw [List.length_append,lx,ly,len],?_⟩
  · intro z m
    rw [List.mem_append,p.mem_iff,q.flatten.mem_iff,List.flatten_append]
    rcases List.mem_append.mp m with xx | yy
    · rcases List.mem_append.mp (sx xx) with v | d
      · exact .inl (List.mem_append_left _ v)
      exact .inr (List.mem_append_left _ d)
    rcases List.mem_append.mp (sy yy) with v | d
    · exact .inl (List.mem_append_right _ v)
    exact .inr (List.mem_append_right _ d)
  intro J m
  rcases List.mem_append.mp (q.subset m) with ma | mb
  · obtain ⟨one,ok⟩ := ax J ma
    have inside (u : Nat) (mu : u ∈ J) (inXY : u ∈ X++Y) : u ∈ X :=
      (List.mem_append.mp inXY).resolve_right
        (fun uy => sep u (List.mem_append_right _ (group_mem ma mu)) (sy uy))
    refine ⟨fun u mu xy v mv zv => one u mu (inside _ mu xy) v mv (inside _ mv zv),?_⟩
    intro u mu xy
    obtain ⟨incl,free⟩ := ok u mu (inside _ mu xy)
    refine ⟨fun i m => p.symm.subset (List.mem_append_left _ (incl m)),?_⟩
    intro i t w
    exact (List.mem_append.mp w).elim (free _ t)
      (fun iy => sep _ (List.mem_append_left _ (incl t)) (sy iy))
  obtain ⟨one,ok⟩ := by' J mb
  have inside (u : Nat) (mu : u ∈ J) (inXY : u ∈ X++Y) : u ∈ Y :=
    (List.mem_append.mp inXY).resolve_left
      (fun ux => sep u (sx ux) (List.mem_append_right _ (group_mem mb mu)))
  refine ⟨fun u mu xy v mv zv => one u mu (inside _ mu xy) v mv (inside _ mv zv),?_⟩
  intro u mu xy
  obtain ⟨incl,free⟩ := ok u mu (inside _ mu xy)
  refine ⟨fun i m => p.symm.subset (List.mem_append_right _ (incl m)),?_⟩
  intro i t w
  exact (List.mem_append.mp w).elim
    (fun ix => sep _ (sx ix) (List.mem_append_left _ (incl t))) (free _ t)

theorem Rich.merge {h k : Nat} (s : Data N L C) (p : L.Perm (M++V))
    (q : C.Perm (A++B)) (a : Rich (Fits N M A) h) (b : Rich (Fits N V B) k) :
    Rich (Fits N L C) (h+k) := by
  have sep := (s.split p q).2.2
  exact a.product b (U:=M++A.flatten) (fun _ x => x.2.1)
    (fun _ y => sep.symm.subset y.2.1 (List.Subset.refl _))
    (fun _ _ => Fits.combine p q sep)

theorem Data.trivial (s : Data N L C) : Rich (Fits N L C) 0 := by
  obtain ⟨n,_,d⟩ := nodup_split s.clean
  refine Rich.single (X:=L) ⟨n,fun _ m => List.mem_append_left _ m,rfl,?_⟩
  intro H h
  exact ⟨fun i m a => False.elim (d i a (group_mem h m)),
    fun i m a => False.elim (d i a (group_mem h m))⟩

theorem count_perm (N : Neighbors) (p : C.Perm A) :
    count N C = count N A :=
  (p.flatten.filter _).length_eq

theorem count_append (N : Neighbors) (A B : Groups) :
    count N (A++B) = count N A + count N B := by
  simp [count,priv]

theorem count_cons (N : Neighbors) (H : Labels) (A : Groups) :
    count N (H::A) = (priv N H).length + count N A := by
  simp [count,priv]

theorem no_private (t : Hierarchy (Edges x N) L A) (away : x ∉ L) :
    count N A = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply Classical.byContradiction
  intro nonempty
  obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨m,_,v⟩ := mem_priv.mp my
  obtain ⟨H,mh,m⟩ := List.mem_flatten.mp m
  exact away (t.bound H mh x _ ⟨_,m,.inr ⟨v,rfl⟩⟩).1

theorem attach (s : Data N L A) (t : Hierarchy (Edges x N) L A)
    (m : y ∈ A.flatten) : N y ⊆ L := by
  obtain ⟨H,h,yh⟩ := List.mem_flatten.mp m
  rcases s.shape y m with ⟨b,e⟩ | ⟨a,b,e⟩
  · have q := (t.bound H h x b ⟨y,yh,.inr ⟨e,rfl⟩⟩).2
    simpa [e] using q
  obtain ⟨left,right⟩ := t.bound H h a b ⟨y,yh,.inl e⟩
  simp [e,left,right]

end HHW.ExactPairs.Rainbow
