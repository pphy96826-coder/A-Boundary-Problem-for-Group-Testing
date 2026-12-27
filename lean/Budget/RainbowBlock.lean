import Budget.RainbowOptions

/-!
# Costs below a node on the path to a fixed label
-/

namespace HHW.ExactPairs.Rainbow

variable {N : Neighbors} {x : Nat} {H D L X : Labels} {A : Groups}

structure Block (x : Nat) (N : Neighbors) (L : Labels) (A : Groups)
    (H : Labels) : Prop where
  data : Data N L (H::A)
  tree : Hierarchy (Edges x N) L A
  used : ∀ y ∈ priv N H, N y ⊆ L

theorem Block.localData (b : Block x N L A H) :
    Data N L A ∧ H.Nodup ∧ Avoid H (L++A.flatten) := by
  obtain ⟨nl,nh,d⟩ := nodup_split b.data.clean
  rw [List.flatten_cons] at nh d
  obtain ⟨hh,aa,ha⟩ := nodup_split nh
  have la : Avoid L A.flatten := fun u m n => d u m (List.mem_append_right _ n)
  have hl : Avoid H L := fun u m n => d u n (List.mem_append_left _ m)
  exact ⟨⟨la.nd nl aa,fun _ m => b.data.many _ (.tail _ m),
    fun _ m => b.data.shape _ (List.mem_append_right _ m)⟩,hh,(hl.symm.join ha.symm).symm⟩

theorem Block.single (b : Block x N L A H) (one : L.length=1) :
    Rich (Fits N L (H::A)) (priv N H).length := by
  have t := b.tree.size
  have nil : A=[] := List.length_eq_zero_iff.mp (by omega)
  subst A
  obtain ⟨s,nh,h⟩ := b.localData
  obtain ⟨nl,_,_⟩ := nodup_split b.data.clean
  have sub : priv N H ⊆ H := (List.filter_sublist ..).subset
  have sep := (h.subset sub (by simp : L ⊆ L++([] : Groups).flatten)).symm
  have np : (priv N H).Nodup := List.Pairwise.filter _ nh
  have pos : 0 < (L++priv N H).length := by rw [List.length_append]; omega
  have pick := choices (sep.nd nl np) (List.length_pos_iff.mp pos)
  refine pick.relax (by rw [List.length_append]; omega) ?_
  rintro _ ⟨i,m,rfl⟩
  refine ⟨by simp,?_,one.symm,?_⟩
  · intro j mj
    have e : j=i := by simpa using mj
    subst j
    rcases List.mem_append.mp m with il | ip
    · exact List.mem_append_left _ il
    exact List.mem_append_right _ (group_mem (.head _) (sub ip))
  intro J mj
  have jh : J=H := by simpa using mj
  subst J
  refine ⟨by simp [AtMost]; grind,?_⟩
  intro y yh yi
  have e : y=i := by simpa using yi
  subst y
  have no : i ∉ L := fun w => h _ yh (List.mem_append_left _ w)
  have incl := b.used i ((List.mem_append.mp m).resolve_left no)
  refine ⟨incl,?_⟩
  intro z zn zi
  have eq : z=i := by simpa using zi
  exact no (eq ▸ incl zn)

theorem Block.all_choices (b : Block x N L A H) (live : priv N H ≠ []) :
    Rich (Fits N L (H::A)) ((priv N H).length-1+weight A) := by
  obtain ⟨s,nh,h⟩ := b.localData
  have ha : Avoid H A.flatten := fun z m n => h z m (List.mem_append_right _ n)
  have ⟨_,na,_⟩ := nodup_split s.clean
  have p := choices (List.Pairwise.filter _ nh) live
  have t := picks na s.many
  have sub : priv N H ⊆ H := (List.filter_sublist ..).subset
  refine p.product t (U:=H) ?_ (fun Y y => ha.symm.subset y.2.1
    (List.Subset.refl _)) ?_
  · rintro _ ⟨i,m,rfl⟩
    simpa using sub m
  rintro _ Y ⟨i,m,rfl⟩ ⟨ny,sy,ly,one⟩
  have mh := sub m
  have iy : i ∉ Y := fun v => ha i mh (sy v)
  have sz := b.tree.size
  have su : [i]++Y ⊆ (H::A).flatten := by
    intro z mz
    rcases List.mem_append.mp mz with eq | yz
    · have e : z=i := by simpa using eq
      exact List.mem_append_left _ (e.symm ▸ mh)
    exact List.mem_append_right _ (sy yz)
  have free := (nodup_split b.data.clean).2.2.subset (List.Subset.refl _) su
  refine ⟨by simpa using List.nodup_cons.mpr ⟨iy,ny⟩,
    fun _ q => List.mem_append_right _ (su q),by simp [ly,sz],?_⟩
  intro J mj
  rcases List.mem_cons.mp mj with rfl | ma
  · have eq (u : Nat) (mu : u ∈ J) (v : u ∈ [i]++Y) : u=i := by
      have := (List.mem_append.mp v).resolve_right (fun q => ha _ mu (sy q))
      simpa using this
    refine ⟨fun u mu q v mv r => (eq v mv r).trans (eq u mu q).symm,?_⟩
    intro u mu q
    have e := eq u mu q
    subst u
    have f := b.used i m
    exact ⟨f,free.subset f (List.Subset.refl _)⟩
  have inTail (u : Nat) (mu : u ∈ J) (q : u ∈ [i]++Y) : u ∈ Y := by
    rcases List.mem_append.mp q with eq | yz
    · have e : u=i := by simpa using eq
      exact False.elim (ha _ mh (e ▸ group_mem ma mu))
    exact yz
  refine ⟨fun u mu q v mv r => one J ma u mu (inTail u mu q) v mv (inTail v mv r),?_⟩
  intro u mu _
  have f := attach s b.tree (group_mem ma mu)
  exact ⟨f,free.subset f (List.Subset.refl _)⟩

theorem Block.two (b : Block x N L [D] H) (live : priv N H ≠ [])
    (small : H.length=2) :
    Rich (Fits N L (H::[D])) ((priv N H).length+1) := by
  obtain ⟨s,nh,h⟩ := b.localData
  obtain ⟨nl,na,sep⟩ := nodup_split s.clean
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at na sep h
  have hl : Avoid H L := fun z m n => h z m (List.mem_append_left _ n)
  have hd : Avoid H D := fun z m n => h z m (List.mem_append_right _ n)
  have np : (priv N H).Nodup := List.Pairwise.filter _ nh
  have sub : priv N H ⊆ H := (List.filter_sublist ..).subset
  have tiny := np.length_le_of_subset sub
  have sz : L.length=2 := b.tree.size.symm
  have opts : ∀ i, ∃ z, i ∈ priv N H → z ∈ L ∧ z ∉ N i := by
    intro i
    by_cases m : i ∈ priv N H
    · have e : (N i).length=1 := of_decide_eq_true (List.mem_filter.mp m).2
      have v : ∃ z ∈ L, z ∉ N i := by
        apply Classical.byContradiction
        intro no
        have f : L ⊆ N i := fun z mz => Classical.byContradiction (fun n => no ⟨z,mz,n⟩)
        have := nl.length_le_of_subset f
        omega
      obtain ⟨z,mz,nz⟩ := v
      exact ⟨z,fun _ => ⟨mz,nz⟩⟩
    exact ⟨0,fun v => False.elim (m v)⟩
  obtain ⟨other,opt⟩ := Classical.axiomOfChoice opts
  have fam := rich_options (other:=other) np na live (by omega) (s.many _ (.head _))
    (hd.subset sub (List.Subset.refl _)) (fun i m =>
      ⟨sep _ (opt i m).1,fun p => hl _ (sub p) (opt i m).1⟩)
  refine fam.relax (Nat.le_refl _) ?_
  rintro _ ⟨i,mi,j,mj,rfl⟩
  have ih := sub mi
  have od := opt _ mi
  have place : j ∈ L ∨ j ∈ D := (List.mem_cons.mp mj).imp (fun (e : j=other i) => e.symm ▸ od.1) id
  have out : j ∉ H := fun m => place.elim (hl _ m) (hd _ m)
  have ij : i ≠ j := fun eq => out (eq ▸ ih)
  refine ⟨by simp [ij],?_,sz.symm,?_⟩
  · intro z m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact List.mem_append_right _ (group_mem (.head _) ih)
    exact place.elim (List.mem_append_left _)
      (fun y => List.mem_append_right _ (group_mem (.tail _ (.head _)) y))
  intro J m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · have eq (u : Nat) (mu : u ∈ J) (q : u ∈ [i,j]) : u=i := by
      simp at q
      exact q.resolve_right (fun e => out (e ▸ mu))
    refine ⟨fun u mu q v mv r => (eq v mv r).trans (eq u mu q).symm,?_⟩
    intro u mu q
    have e := eq u mu q
    subst u
    have f := b.used i mi
    refine ⟨f,?_⟩
    intro z m q
    simp at q
    rcases q with rfl | rfl
    · exact hl _ ih (f m)
    rcases List.mem_cons.mp mj with same | md
    · exact od.2 (same ▸ m)
    exact sep _ (f m) md
  have eq (u : Nat) (mu : u ∈ J) (q : u ∈ [i,j]) : u=j := by
    simp at q
    exact q.resolve_left (fun e => hd _ ih (e ▸ mu))
  refine ⟨fun u mu q v mv r => (eq v mv r).trans (eq u mu q).symm,?_⟩
  intro u mu q
  have e := eq u mu q
  subst u
  have f := attach s b.tree (group_mem (.head _) mu)
  refine ⟨f,?_⟩
  intro z m q
  simp at q
  rcases q with rfl | rfl
  · exact hl _ ih (f m)
  exact sep _ (f m) mu

end HHW.ExactPairs.Rainbow
