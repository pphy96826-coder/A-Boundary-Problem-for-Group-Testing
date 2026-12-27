import Scale43.KBase

/-!
A first query in the presence of disjoint positive triples. Its positive
branch can be restricted to two labels from one triple, or one from each
of two triples. If it touches only one distinguished label, the remaining
two form an isolated positive pair in the negative branch. The proof works
directly with all synchronized cardinalities, including the empty family.
-/

namespace HHW.Scale.Weighted
open HHW.Lower HHW.Synchronization

variable {a b c d h k : Nat} {K R : Pools} {q U V : List Nat}

private structure Frame (h d : Nat) (q : List Nat) (K : Pools) (U : List Nat)
    (R : Pools) : Prop where
  nd : (K.flatten ++ U).Nodup
  three : ∀ p ∈ K, p.length = 3
  sep : Apart K.flatten R
  tree : Both h q (Synchronized (K.flatten ++ U) d (K ++ R))

private theorem Frame.independent (f : Frame h d q K U R) {i : Nat} (hi : i ∈ U) :
    i ∉ K.flatten :=
  fun m => (List.nodup_append.mp f.nd).2.2 i m i hi rfl

private theorem Frame.pos (f : Frame h d q K U R) {p : List Nat}
    (pq : p ⊆ q) (dis : ∀ x ∈ K.flatten, x ∉ p) :
    State h K.length d U (p :: R) := by
  refine ⟨K,rfl,f.nd,f.three,?_,f.tree.2.mono ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact dis
    · exact f.sep _ m
  · rintro Y ⟨ny,sy,ly,meet,par⟩
    have hp := meet p (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨x,xy,xp⟩ := hp
    refine ⟨⟨ny,sy,ly,?_,par⟩,x,xy,pq xp⟩
    intro z hz
    apply meet
    rcases List.mem_append.mp hz with m | m
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (.tail _ m)

private theorem Frame.inside (f : Frame h d q K U R) {p : List Nat}
    (pq : p ⊆ q) (pu : p ⊆ U) : State h K.length d U (p :: R) :=
  f.pos pq (fun _ m n => f.independent (pu n) m)

private theorem Frame.outside (f : Frame h d q K U R)
    (dis : ∀ x ∈ K.flatten, x ∉ q) : State h K.length d (avoid U q) R := by
  have sub : (avoid U q).Sublist U := List.filter_sublist ..
  refine ⟨K,rfl,f.nd.sublist (sub.append_left _),f.three,f.sep,f.tree.1.mono ?_⟩
  rintro Y ⟨ny,sy,ly,meet,par⟩
  refine ⟨⟨ny,sy.trans (sub.append_left _).subset,ly,meet,par⟩,?_⟩
  rintro ⟨x,xy,xq⟩
  rcases List.mem_append.mp (sy xy) with m | m
  · exact dis _ m xq
  · exact of_decide_eq_true (List.mem_filter.mp m).2 xq

private theorem reorder {p : List Nat} (len : p.length = 3) (inc : a ∈ p) (q : List Nat) :
    ∃ b c, p.Perm [a,b,c] ∧ (b ∉ q → c ∉ q) := by
  have e := List.perm_cons_erase inc
  have l := e.length_eq
  generalize p.erase a = rs at e l
  match rs with
  | [] => simp [len] at l
  | [_] => simp [len] at l
  | b :: c :: _ :: _ => simp [len] at l
  | [b,c] =>
    by_cases cq : c ∈ q
    · exact ⟨c,b,e.trans ((List.Perm.swap c b []).cons a),fun m => False.elim (m cq)⟩
    · exact ⟨b,c,e,fun _ => cq⟩

/-- Transfer a selected triple from the symmetric part to the external
    family. The first label is prescribed, and a second queried label,
    when one exists, is placed immediately after it. -/
private theorem Frame.peel (f : Frame h d q K U R) (ha : a ∈ K.flatten) :
    ∃ (L : Pools) (b c : Nat), K.length = L.length + 1 ∧
      (b ∉ q → c ∉ q) ∧ Apart [a,b,c] R ∧
      Frame h d q L (a :: b :: c :: U) ([a,b,c] :: R) := by
  obtain ⟨p,hp,ap⟩ := List.mem_flatten.mp ha
  obtain ⟨b,c,e,srt⟩ := reorder (f.three p hp) ap q
  let L := K.erase p
  have ep : K.Perm (p :: L) := List.perm_cons_erase hp
  have ef : K.flatten.Perm (p ++ L.flatten) := by simpa using ep.flatten
  have refl : K.flatten.Perm (L.flatten ++ [a,b,c]) :=
    ef.trans (List.perm_append_comm.trans (e.append_left _))
  have all : (K.flatten ++ U).Perm (L.flatten ++ a :: b :: c :: U) := by
    simpa [List.append_assoc] using refl.append_right U
  have nd := all.nodup f.nd
  have inside : L.flatten ⊆ K.flatten :=
    fun _ m => refl.symm.subset (List.mem_append_left _ m)
  refine ⟨L,b,c,ep.length_eq,srt,?_,nd,?_,?_,?_⟩
  · intro z hz x hx
    exact f.sep _ hz _ (refl.symm.subset (List.mem_append_right _ hx))
  · exact fun z hz => f.three z (ep.symm.subset (.tail _ hz))
  · intro z hz x hx
    rcases List.mem_cons.mp hz with rfl | m
    · intro xb
      have xu : x ∈ a :: b :: c :: U := by simpa using List.mem_append_left U xb
      exact (List.nodup_append.mp nd).2.2 _ hx _ xu rfl
    · exact f.sep _ m _ (inside hx)
  · have sub : ∀ Y, Synchronized (L.flatten ++ a :: b :: c :: U) d
          (L ++ [a,b,c] :: R) Y → Synchronized (K.flatten ++ U) d (K ++ R) Y := by
      rintro Y ⟨ny,sy,ly,meet,par⟩
      refine ⟨ny,sy.trans all.symm.subset,ly,?_,par⟩
      intro z hz
      rcases List.mem_append.mp hz with m | m
      · rcases List.mem_cons.mp (ep.subset m) with rfl | u
        · obtain ⟨x,xy,xp⟩ := meet [a,b,c] (List.mem_append_right _ List.mem_cons_self)
          exact ⟨x,xy,e.symm.subset xp⟩
        · exact meet z (List.mem_append_left _ u)
      · exact meet z (List.mem_append_right _ (.tail _ m))
    exact ⟨f.tree.1.mono (fun Y m => ⟨sub Y m.1,m.2⟩),
      f.tree.2.mono (fun Y m => ⟨sub Y m.1,m.2⟩)⟩

private theorem parity_closed (away : ∀ p ∈ R, c ∉ p) :
    Pair.Closed c (Synchronized V d R) := by
  intro Y Z T j hy hz e jz jy
  have sub : T ⊆ Y := fun _ m => e.symm.subset (.tail _ m)
  have eql : (j :: T).length = Y.length := e.length_eq.symm
  refine ⟨List.nodup_cons.mpr ⟨fun m => jy (sub m), (List.nodup_cons.mp (hy.1.perm e)).2⟩,
    List.cons_subset.mpr ⟨hz.2.1 jz,sub.trans hy.2.1⟩,eql ▸ ?_,?_,?_⟩
  · exact hy.2.2.1
  · exact fun p hp => Pair.touch_replace (away p hp) (hy.2.2.2.1 p hp) e j
  · unfold Parity
    rw [eql]
    exact hy.2.2.2.2

private theorem Frame.compress
    (f : Frame (h+1) (d+1) q K (a :: b :: c :: U) ([a,b,c] :: R))
    (sep : Apart [a,b,c] R) (dis : ∀ x ∈ K.flatten, x ∉ q)
    (bq : b ∉ q) (cq : c ∉ q) :
    State h K.length d (c :: avoid U (U.filter (fun x => x ∈ q))) R := by
  let D := U.filter (fun x => x ∈ q)
  let W := K.flatten ++ c :: avoid U D
  have inc : (avoid U D).Sublist U := List.filter_sublist ..
  have sub : W.Sublist (K.flatten ++ a :: b :: c :: U) :=
    ((((inc.cons_cons c).cons b).cons a).append_left _)
  have n := (List.nodup_append.mp f.nd).2.1
  have nb := (List.nodup_cons.mp (List.nodup_cons.mp n).2).1
  have bk : b ∉ K.flatten := f.independent (by simp)
  have ck : c ∉ K.flatten := f.independent (by simp)
  have bW : b ∉ W := by
    intro m
    rcases List.mem_append.mp m with m | m
    · exact bk m
    · exact nb ((inc.cons_cons c).subset m)
  have miss : ∀ x ∈ W, x ∉ q := by
    intro x m
    rcases List.mem_append.mp m with m | m
    · exact dis _ m
    rcases List.mem_cons.mp m with rfl | m
    · exact cq
    · obtain ⟨xu,xo⟩ := List.mem_filter.mp m
      exact fun xq => of_decide_eq_true xo (List.mem_filter.mpr ⟨xu,decide_eq_true xq⟩)
  have away : ∀ p ∈ K ++ R, c ∉ p := by
    intro p hp
    rcases List.mem_append.mp hp with m | m
    · exact fun cp => ck (List.mem_flatten.mpr ⟨_,m,cp⟩)
    · exact sep _ m _ (by simp)
  let P := Synchronized W d (K ++ R)
  let Q := fun Y => Synchronized (K.flatten ++ a :: b :: c :: U) (d+1)
    (K ++ [a,b,c] :: R) Y ∧ ¬Touch q Y
  have add : ∀ Y y, P Y → y ∉ Y → (y = b ∨ y = c) → Q (y :: Y) := by
    rintro Y y ⟨ny,sy,ly,meet,par⟩ fresh which
    have inT : y ∈ [a,b,c] := by rcases which with rfl | rfl <;> simp
    have inU : y ∈ a :: b :: c :: U := by rcases which with rfl | rfl <;> simp
    have ymiss : y ∉ q := by rcases which with rfl | rfl <;> assumption
    refine ⟨⟨List.nodup_cons.mpr ⟨fresh,ny⟩,
      List.cons_subset.mpr ⟨List.mem_append_right _ inU,sy.trans sub.subset⟩,
      by simpa using ly,?_,?_⟩,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with m | m
      · exact Pair.touch_cons.mpr (.inr (meet p (List.mem_append_left _ m)))
      rcases List.mem_cons.mp m with rfl | m
      · exact Pair.touch_cons.mpr (.inl inT)
      · exact Pair.touch_cons.mpr (.inr (meet p (List.mem_append_right _ m)))
    · unfold Parity at *
      rw [List.length_cons]
      omega
    · intro hit
      rcases Pair.touch_cons.mp hit with m | ⟨x,xy,xq⟩
      · exact ymiss m
      · exact miss _ (sy xy) xq
  have bc : b ≠ c := fun eq => nb (eq ▸ List.mem_cons_self)
  have left : ∀ Y, P Y → Q (b :: Y) :=
    fun Y m => add Y b m (fun bY => bW (m.2.1 bY)) (.inl rfl)
  refine ⟨K,rfl,f.nd.sublist sub,f.three,
    fun p hp => f.sep p (.tail _ hp),?_⟩
  refine Pair.compress (P := P) (Q := Q) bc f.tree.1 (fun Y m => m.1)
    (fun Y m bY => bW (m.2.1 bY)) (parity_closed away) left ?_
  intro Y m
  by_cases cy : c ∈ Y
  · simp only [Pair.turn, if_pos cy]
    exact left Y m
  · simp only [Pair.turn, if_neg cy]
    exact add Y c m cy (.inr rfl)

private theorem Frame.single
    (f : Frame (h+1) (d+1) q K (a :: b :: c :: U) ([a,b,c] :: R))
    (sep : Apart [a,b,c] R) (dis : ∀ x ∈ K.flatten, x ∉ q)
    (aq : a ∈ q) (bq : b ∉ q) (cq : c ∉ q) :
    Step h (K.length+1) d U R := by
  let D := U.filter (fun x => x ∈ q)
  have du : D ⊆ U := (List.filter_sublist ..).subset
  have dq : D ⊆ q := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have nu := (List.nodup_append.mp f.nd).2.1
  refine .single _ a b c D rfl nu ?_ (f.compress sep dis bq cq)
    (f.inside (List.cons_subset.mpr ⟨aq,dq⟩) ?_)
  · intro p hp x xt
    rcases List.mem_cons.mp hp with rfl | m
    · have disjoint := (List.nodup_append.mp (show ([a,b,c] ++ U).Nodup from nu)).2.2
      exact fun m => disjoint _ xt _ (du m) rfl
    · exact sep _ m _ xt
  · intro x m
    rcases List.mem_cons.mp m with rfl | m
    · exact .head _
    · exact .tail _ (.tail _ (.tail _ (du m)))

private theorem Frame.step (f : Frame (h+1) (d+1) q K U R) :
    Step h K.length d U R := by
  by_cases touch : Touch q K.flatten
  · obtain ⟨a,ak,aq⟩ := touch
    obtain ⟨L,b,c,len,srt,sep,g⟩ := f.peel ak
    rw [len]
    by_cases bq : b ∈ q
    · refine .pair _ a b c rfl (List.nodup_append.mp g.nd).2.1 sep
        (g.inside ?_ ?_)
      · simpa [List.cons_subset] using And.intro aq bq
      · intro i m
        simp at m
        rcases m with rfl | rfl <;> simp
    by_cases other : Touch q L.flatten
    · obtain ⟨x,xl,xq⟩ := other
      obtain ⟨M,y,z,length,_,away,t⟩ := g.peel xl
      refine .cross M.length x y z a b c (by omega) (List.nodup_append.mp t.nd).2.1
        ?_ (t.inside ?_ ?_)
      · intro p hp i m
        have each : i ∈ [x,y,z] ∨ i ∈ [a,b,c] :=
          List.mem_append.mp (show i ∈ [x,y,z] ++ [a,b,c] from m)
        rcases each with it | it
        · exact away _ (.tail _ hp) _ it
        · exact sep _ hp _ it
      · simpa [List.cons_subset] using And.intro xq aq
      · intro i m
        simp at m
        rcases m with rfl | rfl <;> simp
    exact g.single sep (fun i m iq => other ⟨i,m,iq⟩) aq bq (srt bq)
  · have dis : ∀ x ∈ K.flatten, x ∉ q := fun x m xq => touch ⟨x,m,xq⟩
    exact .external q (f.outside dis) (f.pos (List.Subset.refl _) dis)

/-- Every first test admits one of the four routes in Step. The two
    multi-label routes only require the positive child. -/
theorem next_step (t : State (h+2) k (d+1) U R) : Step h k d U R := by
  obtain ⟨K,rfl,nd,three,sep,tree⟩ := t
  cases tree with
  | leaf one =>
    have f : Frame (h+1) (d+1) [] K U R :=
      ⟨nd,three,sep,.leaf (fun Y Z m n => one Y Z m.1 n.1),
        .leaf (fun Y Z m n => one Y Z m.1 n.1)⟩
    exact f.step
  | ask q no yes =>
    exact (show Frame (h+1) (d+1) q K U R from ⟨nd,three,sep,no,yes⟩).step

#print axioms next_step
end HHW.Scale.Weighted
