import StarPath
import Single.Reduction

/-!
# The third query in the shifted problem

For a shifted tree on 3t+1 labels that uses at most 3t-2 tests, assume
B(t)=3t-1. We combine the path restriction with the cost of a single
known positive triple at B(t-1)+2. The opening restrictions apply to
the actual queries of a concrete OR tree, without shrinking the pools.
-/

namespace HHW.Star

open Lower Single Budget.Bridge

variable {n h q t : Nat} {U L : List Nat} {F : List (List Nat)} {u : ORTree n}


variable {A D V : List Nat} {c : Nat → Nat} {R : List (List Nat)}
  {d e k : Nat}

/-- Any upward-stable side information can be retained along an exchange
chain. The predicate is evaluated on each current candidate, including
the current labels. -/
theorem Chain.retain {W : List Nat → Prop} (chain : Chain V e D F)
    (nd : (D ++ V).Nodup) (up : ∀ X i, W X → W (i :: X))
    (tree : Tree h (fun X => Valid (D ++ V) (e+D.length) F X ∧ W X)) :
    Tree (h-D.length) (fun X => Valid V e [] X ∧ W X) := by
  induction chain generalizing h with
  | nil full => exact tree.mono (fun X hx => ⟨full _ hx.1,hx.2⟩)
  | @step a D T F S rest sub left alts ih =>
    obtain ⟨aw,nw⟩ := List.nodup_cons.mp nd
    have out : a ∉ T := fun m => aw (sub m)
    let P := fun X => Valid (D ++ V) (e+D.length) S X ∧ W X
    have fresh : ∀ X, P X → a ∉ X := fun _ hx m => aw (hx.1.2.1 m)
    have short := Star.compress (P := P) tree out (fun _ hx => hx.1.1) fresh
      (fun X Y j hx hy miss cond =>
        ⟨alts X Y j hx.1 hy.1 miss cond,up X j hx.2⟩)
      (fun X hx => ⟨left X hx.1,up X _ hx.2⟩)
    rw [show h-(a::D).length = h-1-D.length by simp; omega]
    exact ih nw short

private theorem fix_items {P Q : List Nat → Prop} (A : List Nat)
    (tree : Tree h Q) (real : ∀ X, P X → Q (A ++ X)) : Tree h P := by
  induction A generalizing Q with
  | nil => exact tree.mono real
  | cons a A ih =>
    have sub : Tree h (fun X => Q (a :: X)) :=
      Pair.simulate_a (a := a) tree (fun _ hx => hx)
    exact ih sub real

/-- A pinned item, a repeated block or an included retained clause
certifies a positive answer. Only pools of size at most g need checking. -/
def CoverExcept (A : List Nat) (c : Nat → Nat) (g : Nat)
    (R F : List (List Nat)) : Prop :=
  ∀ p ∈ F, p.length ≤ g →
    Touch p A ∨ Repeated c p ∨ ∃ r ∈ R, r ⊆ p

/-- A prefix may be compressed while retaining arbitrary positive
constraints. A lists labels fixed defective without a saved test,
D lists deletions charged one test each, and V lists the survivors. -/
theorem Trace.residual (path : Trace U u F q) (nd : U.Nodup)
    (sub : U ⊆ List.range n) (ok : Correct u d h)
    (arrange : (A ++ (D ++ V)).Perm U)
    (count : d = e + D.length + A.length)
    (rep : Represents (D ++ V) V c)
    (cover : CoverExcept A c (V.length-e) R F) :
    Solve (h-q-D.length) V e R := by
  have full := nd.perm arrange.symm
  obtain ⟨na,nw,apart⟩ := List.nodup_append.mp full
  have chain : Chain V e D (blockPairs (D ++ V) c) :=
    chain_of_blocks nw rep (fun _ hx => blockPairs_iff.mpr hx)
  let W := fun X => ∀ r ∈ R, Touch r X
  have up : ∀ X i, W X → W (i :: X) :=
    fun X i hx r hr => Pair.touch_cons.mpr (.inr (hx r hr))
  have tree : Tree (h-q) (fun X =>
      Valid (D ++ V) (e+D.length) (blockPairs (D ++ V) c) X ∧ W X) := by
    apply fix_items A (path.continuation sub ok)
    intro X hx
    obtain ⟨nx,xs,xl,sep⟩ := blockPairs_iff.mp hx.1
    have nx' : (A ++ X).Nodup :=
      List.nodup_append.mpr ⟨na,nx,fun _ ia _ jx => apart _ ia _ (xs jx)⟩
    have xs' : A ++ X ⊆ U := by
      intro i hi
      apply arrange.subset
      exact List.mem_append.mpr ((List.mem_append.mp hi).imp_right (fun m => xs m))
    have xl' : (A ++ X).length = d := by rw [List.length_append,xl]; omega
    refine ⟨nx',xs',xl',?_⟩
    intro p hp
    obtain ⟨np,pu⟩ := path.pools _ hp
    apply Classical.byContradiction
    intro miss
    have size : p.length ≤ V.length-e := by
      have dis : (p ++ (A ++ X)).Nodup := List.nodup_append.mpr
        ⟨np,nx',fun _ ip _ jx eq => miss ⟨_,jx,eq ▸ ip⟩⟩
      have incl : p ++ (A ++ X) ⊆ U :=
        fun _ m => (List.mem_append.mp m).elim (fun h => pu h) (fun h => xs' h)
      have le := dis.length_le_of_subset incl
      have sz := arrange.length_eq
      rw [List.length_append,xl'] at le
      rw [List.length_append,List.length_append] at sz
      omega
    have inside {i : Nat} (ip : i ∈ p) : i ∈ D ++ V :=
      (List.mem_append.mp (arrange.symm.subset (pu ip))).resolve_left
        (fun ia => miss ⟨_,List.mem_append_left _ ia,ip⟩)
    rcases cover _ hp size with ⟨i,ia,ip⟩ | ⟨i,ip,j,jp,ne,eq⟩ | ⟨r,hr,rp⟩
    · exact miss ⟨i,List.mem_append_left _ ia,ip⟩
    · exact ne (sep i (inside ip) (fun ix => miss ⟨i,List.mem_append_right _ ix,ip⟩)
        j (inside jp) (fun jx => miss ⟨j,List.mem_append_right _ jx,jp⟩) eq)
    · obtain ⟨i,ix,ir⟩ := hx.2 _ hr
      exact miss ⟨i,List.mem_append_right _ ix,rp ir⟩
  apply (chain.retain nw up tree).mono
  exact fun X hx => ⟨⟨hx.1,hx.2.1,hx.2.2.1,by simp⟩,hx.2.2.2⟩

/-- A lower bound k on the residual family yields the full additive
budget inequality whenever k is strictly positive. -/
theorem Trace.residual_cost (path : Trace U u F q) (nd : U.Nodup)
    (sub : U ⊆ List.range n) (ok : Correct u d h)
    (arrange : (A ++ (D ++ V)).Perm U)
    (count : d = e + D.length + A.length)
    (rep : Represents (D ++ V) V c)
    (cover : CoverExcept A c (V.length-e) R F) (pos : 0 < k)
    (lower : ∀ j, Solve j V e R → k ≤ j) : q + D.length + k ≤ h := by
  have cost := lower _ (path.residual nd sub ok arrange count rep cover)
  omega

/-- Applies to both boundary budgets. The residual unrestricted
problem costs at least 3e-1 tests for each earlier defective count. -/
theorem Trace.pinned (top : B t = 3*t-1) (path : Trace U u F q)
    (nd : U.Nodup) (sub : U ⊆ List.range n) (ok : Correct u d h)
    (arrange : (A ++ (D ++ V)).Perm U) (count : d = e + D.length + A.length)
    (he : 1 ≤ e) (et : e < t) (size : 3*e+1 ≤ V.length)
    (rep : Represents (D ++ V) V c)
    (cover : CoverExcept A c (V.length-e) [] F) :
    q + 3*d ≤ h + 2*D.length + 3*A.length + 1 := by
  have nv := (List.nodup_append.mp (List.nodup_append.mp (nd.perm arrange.symm)).2.1).2.1
  have mono := earlier_floor top he et size
  have cost := path.residual_cost nd sub ok arrange count rep cover
    (by omega : 0 < 3*e-1)
    (fun _ sol => Nat.le_trans mono ((M_labels nv).mpr sol))
  omega

/-- Retaining an arbitrary positive pool of size at least three costs
at most one unit in the lower bound. -/
theorem Trace.pinned_large (top : B t = 3*t-1) (path : Trace U u F q)
    (nd : U.Nodup) (sub : U ⊆ List.range n) (ok : Correct u d h)
    (arrange : (A ++ (D ++ V)).Perm U) (count : d = e + D.length + A.length)
    (he : 1 ≤ e) (et : e < t) (size : B e+2 ≤ V.length)
    (rep : Represents (D ++ V) V c) (nl : L.Nodup) (lv : L ⊆ V)
    (large : 3 ≤ L.length) (cover : CoverExcept A c (V.length-e) [L] F) :
    q + 3*d ≤ h + 2*D.length + 3*A.length + 2 := by
  have nv := (List.nodup_append.mp (List.nodup_append.mp (nd.perm arrange.symm)).2.1).2.1
  have lower : ∀ j, Solve j V e [L] → 3*e-2 ≤ j := by
    intro j sol
    have upper := (H_labels nv nl lv).mpr sol
    have mono := H_s_mono V.length e large
    have nums := H_n_mono 3 e size
    have single := three_second he
    have value := Profile.next2 he
    have growth := (B_growth (d := e+1) (e := t) (by omega) et).2
    omega
  have cost := path.residual_cost nd sub ok arrange count rep cover
    (by omega : 0 < 3*e-2) lower
  omega


private theorem first_pos (ht : 2 ≤ t) (top : B t = 3*t-1)
    (path : Trace U u F q) (nd : U.Nodup) (sub : U ⊆ List.range n)
    (size : 3*t-1 ≤ U.length) (cost : 3 ≤ q) (ok : Correct u t (3*t-2))
    {a : Nat} (au : a ∈ U) (all : ∀ p ∈ F, a ∈ p) : False := by
  let V := U.erase a
  have perm : ([a] ++ ([] ++ V)).Perm U := (List.perm_cons_erase au).symm
  have count : t = t-1 + ([] : List Nat).length + [a].length := by simp; omega
  have len : V.length = U.length-1 := List.length_erase_of_mem au
  have rep : Represents ([] ++ V) V id := ⟨fun _ hi => hi,fun _ _ => rfl⟩
  have cover : CoverExcept [a] id (V.length-(t-1)) [] F :=
    fun p hp _ => .inl ⟨a,List.mem_cons_self,all p hp⟩
  have bound := path.pinned top nd sub ok perm count
    (by omega) (by omega) (by omega) rep cover
  simp only [List.length_cons,List.length_nil] at bound
  omega

/-- For q≥3, two labels shared by some positive rows cannot coexist
with a common large subset of all remaining positive rows. The label
whose deletion would damage that subset can instead be pinned bad. -/
theorem Trace.no_pair_and_large (ht : 2 ≤ t) (top : B t = 3*t-1)
    (path : Trace U u F q) (nd : U.Nodup) (sub : U ⊆ List.range n)
    (size : 3*t-1 ≤ U.length) (room : B (t-1)+3 ≤ U.length)
    (cost : 3 ≤ q) (ok : Correct u t (3*t-2))
    {a b : Nat} (au : a ∈ U) (bu : b ∈ U) (ab : a ≠ b)
    (nl : L.Nodup) (lu : L ⊆ U) (large : 3 ≤ L.length)
    (all : ∀ p ∈ F, (a ∈ p ∧ b ∈ p) ∨ L ⊆ p) : False := by
  have al : a ∉ L := by
    intro inside
    apply first_pos ht top path nd sub size cost ok au
    exact fun p hp => (all _ hp).elim And.left (fun inc => inc inside)
  let V := U.erase a
  let f := fun i : Nat => if i = a then b else i
  have perm : ([] ++ ([a] ++ V)).Perm U := (List.perm_cons_erase au).symm
  have count : t = t-1 + [a].length + ([] : List Nat).length := by simp; omega
  have len : V.length = U.length-1 := List.length_erase_of_mem au
  have sl : L ⊆ V := fun _ m => nd.mem_erase_iff.mpr ⟨fun eq => al (eq ▸ m),lu m⟩
  have rep : Represents ([a] ++ V) V f := by
    constructor
    · intro i hi
      by_cases ia : i = a
      · simpa [f,ia] using (nd.mem_erase_iff.mpr ⟨ab.symm,bu⟩ : b ∈ V)
      · simpa [f,ia] using (List.mem_cons.mp hi).resolve_left ia
    · exact fun i hi => if_neg (nd.mem_erase_iff.mp hi).1
  have cover : CoverExcept [] f (V.length-(t-1)) [L] F := by
    intro p hp _
    rcases all _ hp with ⟨ap,bp⟩ | inc
    · exact .inr (.inl ⟨a,ap,b,bp,ab,by simp [f]⟩)
    · exact .inr (.inr ⟨L,List.mem_cons_self,inc⟩)
  have bound := path.pinned_large top nd sub ok perm count
    (by omega) (by omega) (by omega) rep nl sl large cover
  simp only [List.length_cons,List.length_nil] at bound
  omega

/-- A label already common to two positive rows cannot be tested again
when the other rows have a common triple. -/
theorem Trace.no_pin_and_large (ht : 2 ≤ t) (top : B t = 3*t-1)
    (path : Trace U u F q) (nd : U.Nodup) (sub : U ⊆ List.range n)
    (room : B (t-1)+3 ≤ U.length) (cost : 4 ≤ q) (ok : Correct u t (3*t-2))
    {a : Nat} (au : a ∈ U) (al : a ∉ L)
    (nl : L.Nodup) (lu : L ⊆ U) (large : 3 ≤ L.length)
    (all : ∀ p ∈ F, a ∈ p ∨ L ⊆ p) : False := by
  let V := U.erase a
  have perm : ([a] ++ ([] ++ V)).Perm U := (List.perm_cons_erase au).symm
  have count : t = t-1 + ([] : List Nat).length + [a].length := by simp; omega
  have len : V.length = U.length-1 := List.length_erase_of_mem au
  have sl : L ⊆ V := fun _ m => nd.mem_erase_iff.mpr ⟨fun eq => al (eq ▸ m),lu m⟩
  have rep : Represents ([] ++ V) V id := ⟨fun _ hi => hi,fun _ _ => rfl⟩
  have cover : CoverExcept [a] id (V.length-(t-1)) [L] F := by
    intro p hp _
    rcases all _ hp with ap | inc
    · exact .inl ⟨a,List.mem_cons_self,ap⟩
    · exact .inr (.inr ⟨L,List.mem_cons_self,inc⟩)
  have bound := path.pinned_large top nd sub ok perm count
    (by omega) (by omega) (by omega) rep nl sl large cover
  simp only [List.length_cons,List.length_nil] at bound
  omega

private theorem subset_pool (p : Pool n) : idx p.items ⊆ List.range n := by
  have s : idx p.items ⊆ List.range p.items.length := (List.filter_sublist ..).subset
  rwa [p.length_eq] at s

private theorem whole (p : Pool n) : restrictPool (List.range n) p = idx p.items := by
  apply List.filter_eq_self.mpr
  intro i hi
  exact decide_eq_true (subset_pool p hi)

variable {p w s : Pool n} {u₁ u₂ u₃ v : ORTree n}

private theorem three_hit :
    Trace (List.range n) (.ask p u₁ (.ask w u₂ (.ask s u₃ v)))
      [idx p.items,idx w.items,idx s.items] 3 := by
  rw [← whole p, ← whole w, ← whole s]
  exact .hit (.hit (.hit (.nil _)))

/-- The third query cannot contain a shared item of the first two. -/
theorem shifted_avoid (ht : 2 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+1)
    (ok : Correct (.ask p u₁ (.ask w u₂ (.ask s u₃ v))) t (3*t-2))
    {a : Nat} (ap : a ∈ idx p.items) (aw : a ∈ idx w.items) :
    a ∉ idx s.items := by
  intro as'
  have path := @three_hit n p w s u₁ u₂ u₃ v
  apply first_pos ht top path List.nodup_range (List.Subset.refl _)
    (by simp; omega) (by decide) ok (subset_pool p ap)
  simp [ap,aw,as']

/-- The third query shares at most one item with each previous query. -/
theorem shifted_overlap (ht : 2 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+1)
    (ok : Correct (.ask p u₁ (.ask w u₂ (.ask s u₃ v))) t (3*t-2))
    {a b : Nat} (together : (a ∈ idx p.items ∧ b ∈ idx p.items) ∨
      (a ∈ idx w.items ∧ b ∈ idx w.items))
    (as' : a ∈ idx s.items) (bs : b ∈ idx s.items) : a = b := by
  apply Classical.byContradiction
  intro ne
  have path := @three_hit n p w s u₁ u₂ u₃ v
  have sizes := shifted_two ht top len ok
  have room := (B_bounds (by omega : 1 ≤ t-1)).2
  have well (r : Pool n) : (idx r.items).Nodup :=
    List.nodup_range.sublist (List.filter_sublist ..)
  have pos {L : List Nat} := path.no_pair_and_large (L := L) ht top List.nodup_range (List.Subset.refl _)
    (by simp; omega) (by simp; omega) (by decide) ok (subset_pool s as') (subset_pool s bs) ne
  rcases together with ⟨ap,bp⟩ | ⟨aw,bw⟩
  · apply pos (well w) (subset_pool w) sizes.2
    simp [ap,bp,as',bs]
  · apply pos (well p) (subset_pool p) sizes.1
    simp [aw,bw,as',bs]


private theorem pair_of_length {p : List Nat} (nd : p.Nodup) (sz : 2 ≤ p.length) :
    ∃ a ∈ p, ∃ b ∈ p, a ≠ b := by
  cases p with
  | nil => simp at sz
  | cons a tl =>
    cases tl with
    | nil => simp at sz
    | cons b tl =>
      exact ⟨a,List.mem_cons_self,b,.tail _ List.mem_cons_self,
        fun eq => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl eq))⟩

private theorem after_small (p s : Pool n) (large : 3 ≤ (idx p.items).length)
    (one : ∀ {a b}, a ∈ idx p.items → b ∈ idx p.items →
      a ∈ idx s.items → b ∈ idx s.items → a = b) :
    let P := restrictPool (avoid (List.range n) (idx s.items)) p
    2 ≤ P.length ∧ (P.length = 2 →
      (idx p.items).length = 3 ∧ ∃ a ∈ idx p.items, a ∈ idx s.items) := by
  let U := avoid (List.range n) (idx s.items)
  let P := restrictPool U p
  have nd : (idx p.items).Nodup := List.nodup_range.sublist (List.filter_sublist ..)
  by_cases common : ∃ a ∈ idx p.items, a ∈ idx s.items
  · obtain ⟨a,ap,as'⟩ := common
    have sub : idx p.items ⊆ a :: P := by
      intro b bp
      by_cases bs : b ∈ idx s.items
      · exact List.mem_cons.mpr (.inl (one bp ap bs as'))
      · exact .tail _ (mem_restrictPool.mpr ⟨bp,in_avoid.mpr ⟨subset_pool p bp,bs⟩⟩)
    have len := nd.length_le_of_subset sub
    rw [List.length_cons] at len
    change 2 ≤ P.length ∧ (P.length = 2 → _)
    exact ⟨by omega,fun eq => ⟨by omega,a,ap,as'⟩⟩
  · have sub : idx p.items ⊆ P := fun i ip =>
      mem_restrictPool.mpr ⟨ip,in_avoid.mpr ⟨subset_pool p ip,fun is' => common ⟨i,ip,is'⟩⟩⟩
    have len := nd.length_le_of_subset sub
    change 2 ≤ P.length ∧ (P.length = 2 → _)
    exact ⟨by omega,fun eq => False.elim (by omega)⟩

private theorem pair_perm {a b : Nat} {L : List Nat} (nd : L.Nodup)
    (sz : L.length ≤ 2) (ab : a ≠ b) (al : a ∈ L) (bl : b ∈ L) : L.Perm [a,b] := by
  apply (List.perm_ext_iff_of_nodup nd (by simp [ab])).mpr
  intro i
  constructor
  · intro il
    apply Classical.byContradiction
    intro no
    have trio : (i :: [a,b]).Nodup := List.nodup_cons.mpr ⟨no,by simp [ab]⟩
    have sub : i :: [a,b] ⊆ L := by simp [List.cons_subset,il,al,bl]
    have hi := trio.length_le_of_subset sub
    simp only [List.length_cons,List.length_nil] at hi
    omega
  · intro m
    simp at m
    rcases m with rfl | rfl <;> assumption

/-- A third test of size at most two must be a cross pair between
two disjoint triples. The negative branch forces an exact earlier
minimax value. We use t≥10 only for B(t-1)<3(t-1). -/
theorem shifted_cross (ht : 10 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+1)
    (ok : Correct (.ask p u₁ (.ask w u₂ (.ask s u₃ v))) t (3*t-2))
    (small : (idx s.items).length ≤ 2) :
    (idx p.items).length = 3 ∧ (idx w.items).length = 3 ∧
    (∀ i ∈ idx p.items, i ∉ idx w.items) ∧
    (∃ a ∈ idx p.items, ∃ b ∈ idx w.items, (idx s.items).Perm [a,b]) ∧
    M (3*t-3) (t-2) = 3*t-7 := by
  let U := avoid (List.range n) (idx s.items)
  let P := restrictPool U p
  let W := restrictPool U w
  have lo : 2 ≤ t := by omega
  have nd : U.Nodup := avoid_nd List.nodup_range _
  have sub : U ⊆ List.range n := fun _ hi => (in_avoid.mp hi).1
  have ns : (idx s.items).Nodup := List.nodup_range.sublist (List.filter_sublist ..)
  have nu : U.length = n - (idx s.items).length := by
    simpa using avoid_len List.nodup_range ns (subset_pool s)
  have room := B_strict (by omega : 9 ≤ t-1)
  have path : Trace U (.ask p u₁ (.ask w u₂ (.ask s u₃ v))) [P,W] 3 :=
    .hit (.hit (.miss (fun _ hi => (in_avoid.mp hi).2) (.nil _)))
  obtain ⟨np,pu⟩ := path.pools P List.mem_cons_self
  obtain ⟨nw,wu⟩ := path.pools W (.tail _ List.mem_cons_self)
  obtain ⟨lp,lw⟩ := shifted_two lo top len ok
  have hp := after_small p s lp
    (fun ap bp => shifted_overlap lo top len ok (.inl ⟨ap,bp⟩))
  have hw := after_small w s lw
    (fun aw bw => shifted_overlap lo top len ok (.inr ⟨aw,bw⟩))
  change 2 ≤ P.length ∧ (P.length = 2 → _) at hp
  change 2 ≤ W.length ∧ (W.length = 2 → _) at hw
  have dis (i : Nat) (ip : i ∈ idx p.items) (iw : i ∈ idx w.items) : False := by
    have is' := shifted_avoid lo top len ok ip iw
    have iu : i ∈ U := in_avoid.mpr ⟨subset_pool p ip,is'⟩
    apply first_pos lo top path nd sub (by omega) (by decide) ok iu
    intro r hr
    rcases List.mem_cons.mp hr with rfl | rem
    · exact mem_restrictPool.mpr ⟨ip,iu⟩
    · rcases List.mem_singleton.mp rem with rfl
      exact mem_restrictPool.mpr ⟨iw,iu⟩
  obtain ⟨a,ap,b,bp,ab⟩ := pair_of_length np hp.1
  obtain ⟨c,cw,z,zw,cz⟩ := pair_of_length nw hw.1
  have reject {L : List Nat} {x y : Nat} (xu : x ∈ U) (yu : y ∈ U) (xy : x ≠ y) :=
    path.no_pair_and_large (L := L) lo top nd sub (by omega) (by omega) (by decide) ok xu yu xy
  have szp : P.length = 2 := by
    have ub : ¬ 3 ≤ P.length := by
      intro large
      apply reject (wu cw) (wu zw) cz np pu large
      simp [cw,zw]
    omega
  have szw : W.length = 2 := by
    have ub : ¬ 3 ≤ W.length := by
      intro large
      apply reject (pu ap) (pu bp) ab nw wu large
      simp [ap,bp]
    omega
  obtain ⟨op,i,ip,is'⟩ := hp.2 szp
  obtain ⟨ow,j,jw,js⟩ := hw.2 szw
  have ij : i ≠ j := fun eq => dis i ip (eq ▸ jw)
  have perm := pair_perm ns small ij is' js
  refine ⟨op,ow,dis,⟨i,ip,j,jw,perm⟩,?_⟩
  have exact_size := perm.length_eq
  simp only [List.length_cons,List.length_nil] at exact_size
  have pair : Solve (3*t-2-3) U t [[a,b],W] := by
    apply weakenSolve (List.Subset.refl _) _ (path.continuation sub ok)
    intro r hr
    rcases List.mem_cons.mp hr with rfl | rem
    · exact ⟨[a,b],List.mem_cons_self,by simp [List.cons_subset,ap,bp]⟩
    · rcases List.mem_singleton.mp rem with rfl
      exact ⟨W,.tail _ List.mem_cons_self,List.Subset.refl _⟩
  have count : (t-2+1)+1 = t := by omega
  have rem := delete_pair (d := t-2+1) (h := 3*t-2-3) (R := [W])
    nd (pu ap) (pu bp) ab (by rwa [count])
  have sl : W ⊆ U.erase a := by
    intro x xw
    refine nd.mem_erase_iff.mpr ⟨?_,wu xw⟩
    intro eq
    subst x
    exact dis a (mem_restrictPool.mp ap).1 (mem_restrictPool.mp xw).1
  have cap := (H_labels (nd.erase _) nw sl).mpr rem
  rw [List.length_erase_of_mem (pu ap),szw,show U.length-1 = (3*t-3)+1 by omega,
    H_two (by omega)] at cap
  have low := earlier_floor (e := t-2) (m := 3*t-3) top (by omega) (by omega) (by omega)
  omega

/-- When a fourth test occurs on the positive path, it must avoid all
labels shared by two of the first three tests. -/
theorem shifted_fourth {y : Pool n} {u₄ : ORTree n}
    (ht : 10 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+1)
    (ok : Correct (.ask p u₁ (.ask w u₂ (.ask s u₃ (.ask y u₄ v)))) t (3*t-2))
    {a : Nat} (twice : (a ∈ idx p.items ∧ a ∈ idx w.items) ∨
      (a ∈ idx p.items ∧ a ∈ idx s.items) ∨ (a ∈ idx w.items ∧ a ∈ idx s.items)) :
    a ∉ idx y.items := by
  intro ay
  have lo : 2 ≤ t := by omega
  have path : Trace (List.range n) (.ask p u₁ (.ask w u₂ (.ask s u₃ (.ask y u₄ v))))
      [idx p.items,idx w.items,idx s.items,idx y.items] 4 := by
    rw [← whole p,← whole w,← whole s,← whole y]
    exact .hit (.hit (.hit (.hit (.nil _))))
  have room := (B_bounds (by omega : 1 ≤ t-1)).2
  have pos (r : Pool n) (ar : a ∉ idx r.items) (size : 3 ≤ (idx r.items).length) :=
    path.no_pin_and_large lo top List.nodup_range (List.Subset.refl _)
      (by simp; omega) (by decide) ok (subset_pool y ay) ar
      (List.nodup_range.sublist (List.filter_sublist ..)) (subset_pool r) size
  obtain ⟨lp,lw⟩ := shifted_two lo top len ok
  rcases twice with ⟨ap,aw⟩ | ⟨ap,as'⟩ | ⟨aw,as'⟩
  · have ls : 3 ≤ (idx s.items).length := by
      apply Nat.le_of_not_gt
      intro small
      exact (shifted_cross ht top len ok (by omega)).2.2.1 a ap aw
    apply pos s (shifted_avoid lo top len ok ap aw) ls
    simp [ap,aw,ay]
  · apply pos w (fun aw => shifted_avoid lo top len ok ap aw as') lw
    simp [ap,as',ay]
  · apply pos p (fun ap => shifted_avoid lo top len ok ap aw as') lp
    simp [aw,as',ay]

#print axioms shifted_cross
#print axioms shifted_fourth
#print axioms Chain.retain
#print axioms Trace.residual
#print axioms Trace.residual_cost
#print axioms Trace.pinned
#print axioms Trace.pinned_large
#print axioms Trace.no_pair_and_large
#print axioms Trace.no_pin_and_large
#print axioms shifted_avoid
#print axioms shifted_overlap
end HHW.Star
