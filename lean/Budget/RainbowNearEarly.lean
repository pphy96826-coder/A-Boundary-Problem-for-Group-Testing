import Budget.RainbowNearPrivate
import Budget.RainbowNearMerge
import Budget.RainbowTrim
import Budget.RainbowPath
import Budget.RainbowEquality
import Budget.RainbowSaturation

/-!
# Allowing one unit of slack at the earlier graph

For an exceptional crossing edge, remove one endpoint from the
earlier groups only, keeping both independent sets. For an outlier
in the group sizes, the full contact budget is tight. The private
color argument then supplies the required common contact.
-/

namespace HHW.ExactPairs.Rainbow

open Graph (Independent neighbours)

variable {G K : Graph.Edges} {L A H X T Y : Labels} {C B : Groups}
  {p q n g d h : Nat}

private theorem outlier_low (size : Near.Outlier q C)
    (m : H ∈ C) : q ≤ H.length+1 := by
  have := size.1 H m
  unfold Near.Standard Near.AdjacentSize at this
  omega

private theorem outlier_sum (size : Near.Outlier q C) :
    ∀ I ∈ C, ∀ J ∈ C, I ≠ J → 2*q ≤ I.length+J.length+1 := by
  intro I i J j ne
  have li := outlier_low size i
  have lj := outlier_low size j
  by_cases normal : Near.Standard q I
  · unfold Near.Standard at normal
    omega
  have standard : Near.Standard q J :=
    Classical.byContradiction (fun bad => ne (size.2 _ i _ j normal bad))
  unfold Near.Standard at standard
  omega

private theorem outlier_merge (hq : 3 ≤ q) (size : Near.Outlier q C)
    (align : Alignment G L A C B) (link : Linked (contacts G L) C)
    (mem : H ∈ B) (cap : H.length+2 ≤ 2*q) : Merge G L A C H := by
  by_cases eq : q=3
  · exact align.linked mem (by omega)
      (fun I i J j ne => by have := outlier_sum size I i J j ne; omega) link
  apply align.merge mem
  · intro I i J j ne
    have := outlier_sum size I i J j ne
    omega
  intro I i J j _ _ live
  rcases link _ j live with shared | ⟨D,m,_,two,_⟩
  · exact shared
  have := outlier_low size m
  omega

private theorem trim_at {u v : Nat} (dom : A ⊆ List.range n)
    (stable : Independent G A) (cross : Near.Exception G C u v) :
    ∃ a, a ∉ A ∧ ∀ I ∈ C, ∀ J ∈ C, I ≠ J →
      ∀ i ∈ I, i ≠ a → ∀ j ∈ J, j ≠ a → j ∉ neighbours i G := by
  by_cases ua : u ∈ A
  · by_cases va : v ∈ A
    · refine ⟨n,fun m => Nat.lt_irrefl _ (List.mem_range.mp (dom m)),?_⟩
      intro I m J k ne i im _ j jm _ e
      rcases cross _ m _ k ne _ im _ jm e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact stable _ ua _ va e
      exact stable _ va _ ua e
    refine ⟨v,va,?_⟩
    intro I m J k ne i im ia j jm ja e
    exact (cross _ m _ k ne _ im _ jm e).elim (fun t => ja t.2) (fun t => ia t.1)
  refine ⟨u,ua,?_⟩
  intro I m J k ne i im ia j jm ja e
  exact (cross _ m _ k ne _ im _ jm e).elim (fun t => ia t.1) (fun t => ja t.2)

private theorem early_blocks (s : Critical n d h) (hd : 1 ≤ d) (hg : 1 ≤ g)
    (sz : n=d+g) (hq : 3 ≤ q)
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2)+2)
    (late : Scene s.K (contacts s.K A) A B) (last : (A++B.flatten).Perm (List.range n))
    (small : ∀ H ∈ B, H.length+2 ≤ 2*q) :
    ∃ L C, Initial s.G L C ∧ (L++C.flatten ⊆ List.range n) ∧
      (A ⊆ L++C.flatten) ∧ L.length=g+1 ∧ C.length=g ∧
      (∀ H ∈ B, Merge s.G L A C H) ∧ (∀ I ∈ C, Near.Complete s.G I) := by
  obtain ⟨L,X,T,e,xsize,cost⟩ := s.early_isolated hd hg sz
  have early := s.early
  have cap : 2*s.G.length + 2*T.length + g*(q*(q+1)) ≤ 2*(X.length*(q+2))+2 := by
    rw [xsize]
    omega
  obtain ⟨close,_,spent⟩ := e.nearby cap
  obtain ⟨C,flat,len,full,plan⟩ :=
    Near.partition hq s.loopG s.simpleG e.nd.2.1 e.inside close
  have part := (List.Perm.append_left L flat).trans e.partition
  have clean := part.nodup_iff.mpr List.nodup_range
  have cover := part.subset.trans last.symm.subset
  have retain := (List.subset_append_left _ _).trans (last.subset.trans part.symm.subset)
  rcases plan with ⟨normal,u,v,exception⟩ | ⟨sizes,pure,paid⟩
  · have low (I : Labels) (i : I ∈ C) : q ≤ I.length := by
      have := normal _ i
      unfold Near.Standard at this
      omega
    have stable : Independent s.G A := fun _ m _ a t => late.labels _ m _ a (s.old _ _ t)
    obtain ⟨a,out,sep⟩ := trim_at ((List.subset_append_left _ _).trans last.subset)
      stable exception
    have after := trim_initial clean (fun _ m => Nat.le_trans hq (low _ m)) s.loopG e.labels sep
    refine ⟨L,trim a C,after,?_,?_,e.size,(trim_length a C).trans len,?_,trim_complete full a⟩
    · intro z m
      rcases List.mem_append.mp m with zl | zc
      · exact e.left zl
      exact e.right (flat.subset (trim_sub a C zc))
    · intro z m
      rcases List.mem_append.mp (retain m) with zl | zc
      · exact List.mem_append_left _ zl
      exact List.mem_append_right _ (trim_mem.mpr ⟨zc,fun eq => out (eq ▸ m)⟩)
    intro H mem
    exact (merge_wide clean late s.old ((List.subset_append_right _ _).trans cover)
      full low mem (small _ mem)).trimmed out
  obtain ⟨upper,num,all,eq⟩ := spent paid
  have many (I : Labels) (m : I ∈ C) : 2 ≤ I.length := by
    have := outlier_low sizes m
    omega
  have scene := e.scene_of_contacts flat many pure upper
  have pv : (priv (contacts s.G L) C.flatten).Perm (priv (contacts s.G L) X) :=
    List.Perm.filter _ flat
  have cnt : count (contacts s.G L) C = T.length := pv.length_eq.trans num
  have marks := all.trans pv.symm.subset
  have align := Alignment.of_late scene.initial late s.simpleG full
    (fun _ m => e.live (flat.subset m)) cover s.old
  have force := s.forced
  rw [show n-d=g by omega] at force
  have ls := e.size
  have root := (force L e.nd.1 e.left e.labels (Nat.le_of_eq ls.symm)).2.1
  have rig : Rigid s.G (contacts s.G L) s.x L C := by
    intro W nd sub iw big
    have dom := sub.trans part.subset
    have hi : g+1 ≤ W.length := by omega
    exact ⟨(force W nd dom iw hi).2.1,
      fun avoid => e.unique W nd dom iw hi (fun i m k => avoid i m (marks k))⟩
  rw [xsize] at eq
  have linked := scene.private_linked root (by omega) rig
    (fun y _ => List.Pairwise.filter _ (s.simpleG y))
    s.tree part.subset (d:=d-1) (by omega) (by omega) s.domG
    (by rw [Nat.sub_add_cancel hd]; exact fun _ f => f) (by omega)
  exact ⟨L,C,scene.initial,part.subset,retain,e.size,len,
    fun _ m => outlier_merge hq sizes align linked m (small _ m),full⟩

theorem Critical.no_early_slack (s : Critical n d h) (hd : 1 ≤ d)
    (hg : 1 ≤ g) (sz : n=d+g) (hq : 3 ≤ q) (hp : 2 ≤ p)
    (width : p+3 ≤ 2*q)
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2)+2)
    (lcap : 2*h+(g-1)*(p*(p+1)) ≤ 2*(d*(p+2))) : False := by
  obtain ⟨A,Y,l,ysize⟩ := s.late_isolated hg sz
  have late := s.late
  have lateCap : 2*s.K.length + 2*0 + (g-1)*(p*(p+1)) ≤ 2*(Y.length*(p+2)) := by
    rw [ysize]
    omega
  obtain ⟨B,cl,last,bsize,blen,_⟩ := l.scene_at s.simpleK hp lateCap
  have small (H : Labels) (m : H ∈ B) : H.length+2 ≤ 2*q := by
    have := blen _ m
    omega
  obtain ⟨L,C,ce,first,retain,ls,cs,merged,full⟩ :=
    early_blocks s hd hg sz hq ecap cl last small
  have flat : B.flatten ⊆ Y := by
    intro v m
    have either := List.mem_append.mp (l.partition.symm.subset
      (last.subset (List.mem_append_right _ m)))
    exact either.resolve_left (fun a => (nodup_split cl.data.clean).2.2 _ a m)
  obtain ⟨bad⟩ := s.bridge hg sz l ce cl first retain (first.trans last.symm.subset)
    flat ls cs bsize full merged
  exact bad.impossible

theorem no_early_slack (hd : 1 ≤ d) (hg : 1 ≤ g) (sz : n=d+g)
    (hq : 3 ≤ q) (hp : 2 ≤ p) (width : p+3 ≤ 2*q)
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2)+2)
    (lcap : 2*h+(g-1)*(p*(p+1)) ≤ 2*(d*(p+2)))
    (s : Solvable n d h) : False := by
  obtain ⟨path⟩ := critical hd (by omega) s
  exact path.no_early_slack hd hg sz hq hp width ecap lcap

#print axioms no_early_slack

end HHW.ExactPairs.Rainbow
