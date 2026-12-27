import StarDescent

/-!
# Two retained large pools and the fourth test

A short shifted solution with two known large positive pools forces
two disjoint triples and specific smaller-count obstructions. This
restricts the fourth test of the original unrestricted shifted tree.
-/

namespace HHW.Star

open Lower Single Budget.Bridge

variable {e t k q n : Nat} {U V P Q X Y : List Nat} {F : List (List Nat)}
  {u : ORTree n}

private theorem fit_labels (nv : V.Nodup) (xv : X ⊆ V)
    (small : X.length ≤ k) (room : k ≤ V.length) :
    ∃ W : List Nat, W.Nodup ∧ X ⊆ W ∧ W ⊆ V ∧ W.length = k := by
  let L := V.filter (fun i => decide (i ∈ X))
  have nl : L.Nodup := nv.sublist (List.filter_sublist ..)
  have lv : L ⊆ V := (List.filter_sublist ..).subset
  have xl : X ⊆ L := fun _ m => List.mem_filter.mpr ⟨xv m,decide_eq_true m⟩
  have lx : L ⊆ X := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have bound := nl.length_le_of_subset lx
  let T := (avoid V L).take (k-L.length)
  have nt : T.Nodup := (avoid_nd nv L).sublist (List.take_sublist ..)
  have ts : T ⊆ avoid V L := List.take_subset ..
  have size : T.length = k-L.length := by
    unfold T
    rw [List.length_take,avoid_len nv nl lv]
    omega
  refine ⟨L ++ T,List.nodup_append.mpr ⟨nl,nt,?_⟩,
    fun _ m => List.mem_append_left _ (xl m),?_,by rw [List.length_append,size];omega⟩
  · intro i il j jt eq
    exact (in_avoid.mp (ts jt)).2 (eq ▸ il)
  intro i hi
  exact (List.mem_append.mp hi).elim (fun m => lv m) (fun m => (in_avoid.mp (ts m)).1)

private theorem second_must_fail (ht : 10 ≤ e) (top : B t = 3*t-1) (et : e < t)
    (nv : V.Nodup) (size : 3*e+1 ≤ V.length)
    (np : P.Nodup) (pv : P ⊆ V) (lp : P.length = 3)
    (nq : Q.Nodup) (qv : Q ⊆ V) (lq : Q.length ≤ 4)
    (tree : Solve (3*e-4) V e [P,Q]) :
    3*e-4 < H (avoid P Q).length (3*e+1-Q.length) e := by
  have pvq : P ++ Q ⊆ V :=
    fun _ m => (List.mem_append.mp m).elim (fun x => pv x) (fun x => qv x)
  obtain ⟨W,nw,incl,wv,sw⟩ := fit_labels nv pvq (by rw [List.length_append];omega) size
  have pw : P ⊆ W := fun _ m => incl (List.mem_append_left _ m)
  have qw : Q ⊆ W := fun _ m => incl (List.mem_append_right _ m)
  apply Nat.lt_of_not_ge
  intro low
  have first : Solve (3*e-4+1) (avoid W P) e [] := by
    have len := avoid_len nw np pw
    exact (M_labels (avoid_nd nw P)).mp
      (Nat.le_trans (M_le_iff.mpr (individual _ _)) (by omega))
  have second : Solve (3*e-4) (avoid W Q) e [P] := by
    rw [negative_cost nw np pw nq qw,sw]
    exact low
  have plan : Schedule W e (3*e-2) [] [P,Q] := by
    rw [show 3*e-2 = 3*e-4+1+1 by omega]
    exact .step first (.step second .nil)
  have prior := earlier_floor top (by omega : 1 ≤ e) et (Nat.le_of_eq sw.symm)
  have forbid := plan.lower nw wv (by omega) tree
  simp only [List.length_cons,List.length_nil] at forbid
  omega

private theorem must_three (ht : 10 ≤ e) (top : B t = 3*t-1) (et : e < t)
    (nv : V.Nodup) (size : 3*e+1 ≤ V.length)
    (np : P.Nodup) (pv : P ⊆ V) (lp : 3 ≤ P.length)
    (nq : Q.Nodup) (qv : Q ⊆ V) (lq : 3 ≤ Q.length)
    (tree : Solve (3*e-4) V e [P,Q]) : Q.length = 3 := by
  apply Classical.byContradiction
  intro bigger
  have sp : P.take 3 ⊆ P := List.take_subset ..
  have sq : Q.take 4 ⊆ Q := List.take_subset ..
  have tp : (P.take 3).length = 3 := by rw [List.length_take];omega
  have tq : (Q.take 4).length = 4 := by rw [List.length_take];omega
  have small : Solve (3*e-4) V e [P.take 3,Q.take 4] := by
    apply weakenSolve (List.Subset.refl _) _ tree
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact ⟨_,List.mem_cons_self,sp⟩
    · rw [List.mem_singleton.mp h]
      exact ⟨_,.tail _ List.mem_cons_self,sq⟩
  have bad := second_must_fail ht top et nv size (np.sublist (List.take_sublist ..))
    (sp.trans pv) tp (nq.sublist (List.take_sublist ..)) (sq.trans qv) (by omega) small
  have upper := H_upper (avoid (P.take 3) (Q.take 4)).length (3*e+1-(Q.take 4).length) e
  omega

/-- Except in the disjoint-triple case with p(e-1)=2, two large
positive pools cannot save two tests on top of a shifted short budget. -/
theorem two_large (he : 10 ≤ e) (top : B t = 3*t-1) (et : e < t)
    (nv : V.Nodup) (size : 3*e+1 ≤ V.length)
    (np : P.Nodup) (pv : P ⊆ V) (lp : 3 ≤ P.length)
    (nq : Q.Nodup) (qv : Q ⊆ V) (lq : 3 ≤ Q.length)
    (tree : Solve (3*e-4) V e [P,Q]) :
    P.length = 3 ∧ Q.length = 3 ∧ (∀ i ∈ P, i ∉ Q) ∧ Single.p (e-1) = 2 := by
  have q3 := must_three he top et nv size np pv lp nq qv lq tree
  have swap : Solve (3*e-4) V e [Q,P] := by
    apply weakenSolve (List.Subset.refl _) _ tree
    intro p hp
    exact ⟨p,by simpa [or_comm] using hp,List.Subset.refl _⟩
  have p3 := must_three he top et nv size nq qv lq np pv lp swap
  have high := second_must_fail he top et nv size np pv p3 nq qv (by omega) tree
  rw [q3,show 3*e+1-3 = 3*e-2 by omega] at high
  have length : 3 ≤ (avoid P Q).length := by
    apply Nat.le_of_not_gt
    intro small
    have cap := H_s_mono (3*e-2) e (by omega : (avoid P Q).length ≤ 2)
    have saving := save_on_third (e-1) (by omega)
    have twice := H_two (by omega : e-1 < 3*(e-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ e),
      show 3*(e-1)+1 = 3*e-2 by omega] at twice
    omega
  refine ⟨p3,q3,?_,?_⟩
  · intro i ip iq
    have subset : avoid P Q ⊆ P.erase i := by
      intro x m
      obtain ⟨xp,xq⟩ := in_avoid.mp m
      exact np.mem_erase_iff.mpr ⟨fun eq => xq (eq ▸ iq),xp⟩
    have le := (avoid_nd np Q).length_le_of_subset subset
    rw [List.length_erase_of_mem ip] at le
    omega
  · have lim := (avoid_nd np Q).length_le_of_subset
      (show avoid P Q ⊆ P from fun _ m => (in_avoid.mp m).1)
    rw [show (avoid P Q).length = 3 by omega] at high
    have cap := B_strict (by omega : 9 ≤ e-1)
    have lower := (B_growth (by omega : 1 ≤ e-1) (by omega : e-1 ≤ t)).2
    have h := p_three_iff (by omega : 1 ≤ e-1)
    rw [show B (e-1) = 3*e-4 by omega,show 3*e-4+2 = 3*e-2 by omega,
      Nat.sub_add_cancel (by omega : 1 ≤ e)] at h
    have min := (p_spec (by omega : 1 ≤ e-1)).1
    omega

private theorem some_pair (np : P.Nodup) (lp : 2 ≤ P.length) :
    ∃ a ∈ P, ∃ b ∈ P, a ≠ b := by
  cases P with
  | nil => simp at lp
  | cons a tl =>
    cases tl with
    | nil => simp at lp
    | cons b tl =>
      exact ⟨a,List.mem_cons_self,b,.tail _ List.mem_cons_self,
        fun eq => (List.nodup_cons.mp np).1 (List.mem_cons.mpr (.inl eq))⟩

/-- In the exceptional case a single positive triple must retain its
minimum possible cost, even on |V|-1 labels, and the unrestricted cost
two counts earlier also has a sharp cap. -/
theorem two_prices (he : 10 ≤ e) (top : B t = 3*t-1) (et : e < t)
    (nv : V.Nodup) (size : 3*e+1 ≤ V.length)
    (np : P.Nodup) (pv : P ⊆ V) (lp : 3 ≤ P.length)
    (nq : Q.Nodup) (qv : Q ⊆ V) (lq : 3 ≤ Q.length)
    (tree : Solve (3*e-4) V e [P,Q]) :
    H 3 (V.length-1) (e-1) = 3*e-5 ∧ M (V.length-2) (e-2) ≤ 3*e-6 := by
  obtain ⟨_,q3,dis,_⟩ := two_large he top et nv size np pv lp nq qv lq tree
  obtain ⟨a,ap,b,bp,ne⟩ := some_pair np (by omega)
  have reduced : Solve (3*e-4-1) (V.erase a) (e-1) [Q] := by
    apply delete_pair nv (pv ap) (pv bp) ne
    rw [Nat.sub_add_cancel (by omega : 1 ≤ e)]
    apply weakenSolve (List.Subset.refl _) _ tree
    intro p hp
    rcases List.mem_cons.mp hp with rfl | mem
    · exact ⟨[a,b],List.mem_cons_self,by simp [List.cons_subset,ap,bp]⟩
    rw [List.mem_singleton.mp mem]
    exact ⟨Q,.tail _ List.mem_cons_self,List.Subset.refl _⟩
  have qa : Q ⊆ V.erase a := fun _ m =>
    nv.mem_erase_iff.mpr ⟨fun eq => dis a ap (eq ▸ m),qv m⟩
  have upper := (H_labels (nv.erase a) nq qa).mpr reduced
  rw [List.length_erase_of_mem (pv ap),q3] at upper
  constructor
  · have hd : 1 ≤ e-1 := by omega
    have lim := B_strict (by omega : 9 ≤ e-1)
    have mono := H_n_mono 3 (e-1) (by omega : B (e-1)+2 ≤ V.length-1)
    have start := three_second hd
    have val := Profile.next2 hd
    rw [Nat.sub_add_cancel (by omega : 1 ≤ e)] at val
    have step := (B_growth (by omega : 1 ≤ e) (by omega : e ≤ t)).2
    omega
  · have mono := H_s_mono (V.length-1) (e-1) (by decide : 2 ≤ 3)
    have pair := H_two (by omega : e-2 < V.length-2)
    rw [show e-2+1 = e-1 by omega,show V.length-2+1 = V.length-1 by omega] at pair
    omega

/-- The exceptional two-pool configuration forced by a shortened
solution after covering a part of the prefix by a single pair. -/
def TwoException (t m : Nat) (P Q : List Nat) : Prop :=
  P.length = 3 ∧ Q.length = 3 ∧ (∀ i ∈ P, i ∉ Q) ∧ Single.p (t-2) = 2 ∧
  H 3 (m-2) (t-2) = 3*t-8 ∧ M (m-3) (t-3) ≤ 3*t-9

theorem Trace.pair_and_two (ht : 11 ≤ t) (top : B t = 3*t-1)
    (path : Trace U u F q) (nd : U.Nodup) (sub : U ⊆ List.range n)
    (room : 3*t-1 ≤ U.length) (cost : 4 ≤ q) (ok : Correct u t (3*t-2))
    {a b : Nat} (au : a ∈ U) (bu : b ∈ U) (ab : a ≠ b)
    (np : P.Nodup) (pu : P ⊆ U) (lp : 3 ≤ P.length) (ap : a ∉ P)
    (nq : Q.Nodup) (qu : Q ⊆ U) (lq : 3 ≤ Q.length) (aq : a ∉ Q)
    (all : ∀ p ∈ F, (a ∈ p ∧ b ∈ p) ∨ P ⊆ p ∨ Q ⊆ p) :
    TwoException t U.length P Q := by
  have rem : Solve (3*(t-1)-4) (U.erase a) (t-1) [P,Q] := by
    have rest : Solve (3*t-2-q-1) (U.erase a) (t-1) [P,Q] := by
      apply delete_pair nd au bu ab
      rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
      apply weakenSolve (List.Subset.refl _) _ (path.continuation sub ok)
      intro p hp
      rcases all _ hp with ⟨ha,hb⟩ | left | right
      · exact ⟨[a,b],List.mem_cons_self,by simp [List.cons_subset,ha,hb]⟩
      · exact ⟨P,.tail _ List.mem_cons_self,left⟩
      · exact ⟨Q,.tail _ (.tail _ List.mem_cons_self),right⟩
    exact pad rest (by omega)
  have size : (U.erase a).length = U.length-1 := List.length_erase_of_mem au
  have hv : 3*(t-1)+1 ≤ (U.erase a).length := by omega
  have pv : P ⊆ U.erase a := fun _ m =>
    nd.mem_erase_iff.mpr ⟨fun eq => ap (eq ▸ m),pu m⟩
  have qv : Q ⊆ U.erase a := fun _ m =>
    nd.mem_erase_iff.mpr ⟨fun eq => aq (eq ▸ m),qu m⟩
  have he : 10 ≤ t-1 := by omega
  have et : t-1 < t := by omega
  obtain ⟨p3,q3,dis,lim⟩ := two_large he top et (nd.erase a) hv np pv lp nq qv lq rem
  obtain ⟨triple,plain⟩ := two_prices he top et (nd.erase a) hv np pv lp nq qv lq rem
  rw [Nat.sub_sub] at lim
  rw [size,Nat.sub_sub,Nat.sub_sub] at triple plain
  exact ⟨p3,q3,dis,lim,by simpa only [show 3*(t-1)-5 = 3*t-8 by omega] using triple,
    by simpa only [show 3*(t-1)-6 = 3*t-9 by omega] using plain⟩

theorem TwoException.full_size (bad : TwoException t n P Q)
    (ht : 11 ≤ t) (size : n = 3*t+1) :
    Single.p (t-2) = 2 ∧ H 3 (3*(t-2)+5) (t-2) = 3*(t-2)-2 ∧
    M (3*(t-3)+7) (t-3) ≤ 3*(t-3) := by
  obtain ⟨_,_,_,lim,one,two⟩ := bad
  rw [show 3*(t-2)+5 = n-2 by omega,show 3*(t-3)+7 = n-3 by omega]
  exact ⟨lim,by omega,by omega⟩

private theorem within (p : Pool n) : idx p.items ⊆ List.range n := by
  have sub : idx p.items ⊆ List.range p.items.length := (List.filter_sublist ..).subset
  rwa [p.length_eq] at sub

private theorem distinct (p : Pool n) : (idx p.items).Nodup :=
  List.nodup_range.sublist (List.filter_sublist ..)

private theorem full (p : Pool n) : restrictPool (List.range n) p = idx p.items := by
  apply List.filter_eq_self.mpr
  exact fun _ m => decide_eq_true (within p m)

variable {p w s y : Pool n} {u₁ u₂ u₃ u₄ v : ORTree n}

/-- If a fourth positive test captures two items from one earlier test,
any other two large earlier tests must form the exceptional pair. -/
theorem fourth_pair (ht : 11 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+1)
    (ok : Correct (.ask p u₁ (.ask w u₂ (.ask s u₃ (.ask y u₄ v)))) t (3*t-2))
    {a b : Nat} (ay : a ∈ idx y.items) (by' : b ∈ idx y.items) (ab : a ≠ b) :
    (a ∈ idx p.items → b ∈ idx p.items → 3 ≤ (idx s.items).length →
      TwoException t n (idx w.items) (idx s.items)) ∧
    (a ∈ idx w.items → b ∈ idx w.items → 3 ≤ (idx s.items).length →
      TwoException t n (idx p.items) (idx s.items)) ∧
    (a ∈ idx s.items → b ∈ idx s.items →
      TwoException t n (idx p.items) (idx w.items)) := by
  have path : Trace (List.range n) (.ask p u₁ (.ask w u₂ (.ask s u₃ (.ask y u₄ v))))
      [idx p.items,idx w.items,idx s.items,idx y.items] 4 := by
    rw [← full p,← full w,← full s,← full y]
    exact .hit (.hit (.hit (.hit (.nil _))))
  have check (P Q : Pool n) (lp : 3 ≤ (idx P.items).length) (lq : 3 ≤ (idx Q.items).length)
      (ap : a ∉ idx P.items) (aq : a ∉ idx Q.items)
      (all : ∀ r ∈ [idx p.items,idx w.items,idx s.items,idx y.items],
        (a ∈ r ∧ b ∈ r) ∨ idx P.items ⊆ r ∨ idx Q.items ⊆ r) :
      TwoException t n (idx P.items) (idx Q.items) := by
    have result := path.pair_and_two ht top List.nodup_range (List.Subset.refl _)
      (by simp;omega) (by decide) ok (within y ay) (within y by') ab
      (distinct P) (within P) lp ap (distinct Q) (within Q) lq aq all
    simpa only [List.length_range] using result
  obtain ⟨lp,lw⟩ := shifted_two (by omega) top len ok
  have stop := fun h => shifted_fourth (a := a) (by omega) top len ok h ay
  refine ⟨?_,?_,?_⟩
  · intro ap bp ls
    apply check w s lw ls (fun aw => stop (.inl ⟨ap,aw⟩))
      (fun as' => stop (.inr (.inl ⟨ap,as'⟩)))
    simp [ap,bp,ay,by']
  · intro aw bw ls
    apply check p s lp ls (fun ap => stop (.inl ⟨ap,aw⟩))
      (fun as' => stop (.inr (.inr ⟨aw,as'⟩)))
    simp [aw,bw,ay,by']
  · intro as' bs
    apply check p w lp lw (fun ap => stop (.inr (.inl ⟨ap,as'⟩)))
      (fun aw => stop (.inr (.inr ⟨aw,as'⟩)))
    simp [as',bs,ay,by']

/-- Three earlier pools forming a triangle cannot be followed by a small
test. Each earlier pair must lose a label from the opposite pool. -/
theorem fourth_triangle_large (ht : 10 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+1)
    (ok : Correct (.ask p u₁ (.ask w u₂ (.ask s u₃ (.ask y u₄ v)))) t (3*t-2))
    {a b c : Nat} (ap : a ∈ idx p.items) (aw : a ∈ idx w.items)
    (bp : b ∈ idx p.items) (bs : b ∈ idx s.items)
    (cw : c ∈ idx w.items) (cs : c ∈ idx s.items) :
    3 ≤ (idx y.items).length := by
  apply Nat.le_of_not_gt
  intro small
  let U := avoid (List.range n) (idx y.items)
  have nd : U.Nodup := avoid_nd List.nodup_range _
  have sub : U ⊆ List.range n := fun _ m => (in_avoid.mp m).1
  have size : U.length = n-(idx y.items).length := by
    simpa using avoid_len List.nodup_range (distinct y) (within y)
  have room := B_strict (by omega : 9 ≤ t-1)
  have path : Trace U (.ask p u₁ (.ask w u₂ (.ask s u₃ (.ask y u₄ v))))
      [restrictPool U p,restrictPool U w,restrictPool U s] 4 :=
    .hit (.hit (.hit (.miss (fun _ hi => (in_avoid.mp hi).2) (.nil _))))
  have lo : 2 ≤ t := by omega
  have hit (P : Pool n) (i : Nat) (iu : i ∈ U) (ip : i ∉ idx P.items)
      (lp : 3 ≤ (idx P.items).length)
      (all : ∀ r ∈ [restrictPool U p,restrictPool U w,restrictPool U s],
        i ∈ r ∨ restrictPool U P ⊆ r) : ∃ j ∈ idx P.items, j ∈ idx y.items := by
    apply Classical.byContradiction
    intro dis
    have keep : idx P.items ⊆ restrictPool U P := by
      intro j jp
      exact mem_restrictPool.mpr ⟨jp,in_avoid.mpr ⟨within P jp,fun jy => dis ⟨j,jp,jy⟩⟩⟩
    exact path.no_pin_and_large lo top nd sub (by omega) (by decide) ok iu
      (fun m => ip (mem_restrictPool.mp m).1)
      ((distinct P).sublist (List.filter_sublist ..))
      (fun _ m => (mem_restrictPool.mp m).2)
      (Nat.le_trans lp ((distinct P).length_le_of_subset keep)) all
  have au : a ∈ U := in_avoid.mpr
    ⟨within p ap,shifted_fourth ht top len ok (.inl ⟨ap,aw⟩)⟩
  have bu : b ∈ U := in_avoid.mpr
    ⟨within p bp,shifted_fourth ht top len ok (.inr (.inl ⟨bp,bs⟩))⟩
  have cu : c ∈ U := in_avoid.mpr
    ⟨within w cw,shifted_fourth ht top len ok (.inr (.inr ⟨cw,cs⟩))⟩
  obtain ⟨lp,lw⟩ := shifted_two lo top len ok
  have ls : 3 ≤ (idx s.items).length := by
    apply Nat.le_of_not_gt
    intro tiny
    exact (shifted_cross ht top len ok (by omega)).2.2.1 a ap aw
  obtain ⟨j,js,jy⟩ := hit s a au (shifted_avoid lo top len ok ap aw) ls
    (by simp [mem_restrictPool,ap,aw,au])
  obtain ⟨k,kw,ky⟩ := hit w b bu (fun bw => shifted_avoid lo top len ok bp bw bs) lw
    (by simp [mem_restrictPool,bp,bs,bu])
  obtain ⟨l,lp',ly⟩ := hit p c cu (fun cp => shifted_avoid lo top len ok cp cw cs) lp
    (by simp [mem_restrictPool,cw,cs,cu])
  have jk : j ≠ k := fun eq =>
    shifted_fourth ht top len ok (.inr (.inr ⟨eq ▸ kw,js⟩)) jy
  have jl : j ≠ l := fun eq =>
    shifted_fourth ht top len ok (.inr (.inl ⟨eq ▸ lp',js⟩)) jy
  have kl : k ≠ l := fun eq => shifted_fourth ht top len ok (.inl ⟨eq ▸ lp',kw⟩) ky
  have diff : [j,k,l].Nodup := by simp [jk,jl,kl]
  have inside : [j,k,l] ⊆ idx y.items := by simp [List.cons_subset,jy,ky,ly]
  exact Nat.not_lt_of_ge (diff.length_le_of_subset inside) small

#print axioms fourth_pair
#print axioms TwoException.full_size
#print axioms fourth_triangle_large

#print axioms two_prices
#print axioms Trace.pair_and_two

#print axioms two_large

end HHW.Star
