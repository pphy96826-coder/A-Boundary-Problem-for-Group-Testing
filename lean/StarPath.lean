import StarChain
import Single.Core
import Profile
import Budget.Concrete

/-!
# Prefix restrictions at the first possible strict failure

The path is a syntactic prefix of a concrete OR tree. A set of available
labels can omit every previously tested negative pool and may omit further
labels. We require a cover of the positive pools after restriction to those
available labels. The resulting bound certifies reachability as well.
-/

namespace HHW.Star

open Lower Budget.Bridge
open Budget (tests)

variable {n h q d t e m : Nat} {U V D X : List Nat} {F : List (List Nat)}
  {u : ORTree n}

def Covered (D V : List Nat) (e : Nat) (F : List (List Nat)) : Prop :=
  ∃ c, Represents (D ++ V) V c ∧ MeetsBlocks (V.length - e) F c

/-- A lower bound on path cost, including the tests already taken. -/
theorem cover_bound (nd : (D ++ V).Nodup) (he : 0 < e) (lt : e < V.length)
    (pools : ∀ p ∈ F, p.Nodup ∧ p ⊆ D ++ V) (cover : Covered D V e F)
    (tree : Solve (h - q) (D ++ V) (e + D.length) F) :
    q + D.length + M V.length e ≤ h := by
  have chain := (chain_iff_partition nd he (Nat.le_of_lt lt) pools).mpr cover
  obtain ⟨k, hk, eq, sol⟩ := chain.saves nd he lt tree
  have cost := (Single.M_labels (List.nodup_append.mp nd).2.1).mpr sol
  omega

private theorem monotone_M {l : Nat} (le : l ≤ m) (e : Nat) : M l e ≤ M m e :=
  M_le_iff.mpr (down_n_le le (minimax m e).1)

/-- At all earlier defective counts the next threshold already forces
this lower bound, even when individual testing fails at equality. -/
theorem earlier_floor (top : B t = 3*t-1) (he : 1 ≤ e) (et : e < t)
    (large : 3*e+1 ≤ m) : 3*e-1 ≤ M m e := by
  have up := (B_bounds he).2
  by_cases hi : B e = 3*e
  · have floor := Profile.next1 he
    have mono := monotone_M (m := m) (l := B e+1) (by omega) e
    omega
  · have step := (B_growth (d := e+1) (e := t) (by omega) et).2
    have floor := Profile.next2 he
    have mono := monotone_M (m := m) (l := B e+2) (by omega) e
    omega

/-- A concrete OR tree with guarantees only on inputs of the promised weight. -/
def Correct (u : ORTree n) (d h : Nat) : Prop :=
  ∀ xs, xs.length = n → xs.count true = d → u.eval xs = xs ∧ tests u xs ≤ h

def restrictPool (U : List Nat) (p : Pool n) : List Nat :=
  (idx p.items).filter (fun i => decide (i ∈ U))

theorem mem_restrictPool {i : Nat} {p : Pool n} :
    i ∈ restrictPool U p ↔ i ∈ idx p.items ∧ i ∈ U := by simp [restrictPool]

/-- U contains only labels outside all negative tests. Keeping fewer is
allowed. Positive tests are intersected with U, with multiplicities kept. -/
inductive Trace (U : List Nat) : ORTree n → List (List Nat) → Nat → Prop where
  | nil (v : ORTree n) : Trace U v [] 0
  | hit {p : Pool n} {no yes : ORTree n} {F : List (List Nat)} {q : Nat}
      (tail : Trace U yes F q) :
      Trace U (.ask p no yes) (restrictPool U p :: F) (q+1)
  | miss {p : Pool n} {no yes : ORTree n} {F : List (List Nat)} {q : Nat}
      (avoid : ∀ i ∈ U, i ∉ idx p.items) (tail : Trace U no F q) :
      Trace U (.ask p no yes) F (q+1)

theorem Trace.pools (path : Trace U u F q) : ∀ p ∈ F, p.Nodup ∧ p ⊆ U := by
  induction path with
  | nil => simp
  | hit _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨(List.nodup_range.sublist (List.filter_sublist ..)).sublist
        (List.filter_sublist ..), fun _ m => (mem_restrictPool.mp m).2⟩
    · exact ih p hp
  | miss _ _ ih => exact ih

private theorem replay {P : List Nat → Prop}
    (valid : ∀ X, P X → X.Nodup ∧ X ⊆ List.range n)
    (ok : ∀ X, P X → u.eval (vec n X) = vec n X ∧ tests u (vec n X) ≤ h) :
    Tree h P := by
  induction u generalizing P h with
  | leaf ans _ =>
    apply Tree.leaf
    intro X Y hx hy
    have eq : vec n X = vec n Y := (ok X hx).1.symm.trans (ok Y hy).1
    have px := idx_vec (valid X hx).1 (valid X hx).2
    rw [eq] at px
    exact px.symm.trans (idx_vec (valid Y hy).1 (valid Y hy).2)
  | ask p no yes ihNo ihYes =>
    cases h with
    | zero =>
      apply Tree.leaf
      intro X Y hx _
      have bound := (ok X hx).2
      rw [tests] at bound
      omega
    | succ h =>
      refine .ask (idx p.items) ?_ ?_
      · apply ihNo (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, miss⟩
        have eq := Bool.eq_false_iff.mpr (mt (pool_vec (valid Y hy).2 p).mp miss)
        have res := ok Y hy
        simp only [ORTree.eval, tests, eq, Bool.false_eq_true, if_false] at res
        exact ⟨res.1, by omega⟩
      · apply ihYes (fun Y hy => valid Y hy.1)
        rintro Y ⟨hy, hit⟩
        have eq := (pool_vec (valid Y hy).2 p).mpr hit
        have res := ok Y hy
        simp only [ORTree.eval, tests, eq, if_true] at res
        exact ⟨res.1, by omega⟩

private theorem Trace.tail (path : Trace U u F q) (sub : U ⊆ List.range n) :
    ∃ v : ORTree n, ∀ X, X ⊆ U → (∀ p ∈ F, Touch p X) →
      u.eval (vec n X) = v.eval (vec n X) ∧
      tests u (vec n X) = tests v (vec n X) + q := by
  induction path with
  | nil v => exact ⟨v, fun _ _ _ => ⟨rfl,rfl⟩⟩
  | @hit p no yes F q _ ih =>
    obtain ⟨v, ok⟩ := ih
    refine ⟨v, ?_⟩
    intro X hx all
    obtain ⟨i,ix,ip⟩ := all _ List.mem_cons_self
    have eq := (pool_vec (hx.trans sub) p).mpr ⟨i,ix,(mem_restrictPool.mp ip).1⟩
    have res := ok X hx (fun r hr => all r (.tail _ hr))
    simp only [ORTree.eval, tests, eq, if_true, res.1, res.2, Nat.add_assoc, and_self]
  | @miss p no yes F q avoid _ ih =>
    obtain ⟨v, ok⟩ := ih
    refine ⟨v, ?_⟩
    intro X hx all
    have eq : poolOr p.items (vec n X) = false := by
      apply Bool.eq_false_iff.mpr
      intro pos
      obtain ⟨i,ix,ip⟩ := (pool_vec (hx.trans sub) p).mp pos
      exact avoid i (hx ix) ip
    have res := ok X hx all
    simp only [ORTree.eval, tests, eq, Bool.false_eq_true, if_false,
      res.1, res.2, Nat.add_assoc, and_self]

theorem Trace.continuation (path : Trace U u F q) (sub : U ⊆ List.range n)
    (ok : Correct u d h) : Solve (h-q) U d F := by
  obtain ⟨v,tail⟩ := path.tail sub
  apply replay (u := v) (P := Valid U d F) (fun X hx => ⟨hx.1,hx.2.1.trans sub⟩)
  intro X hx
  have size : (vec n X).count true = d := by
    rw [← idx_len, (idx_vec hx.1 (hx.2.1.trans sub)).length_eq, hx.2.2.1]
  have res := ok _ (vec_len n X) size
  obtain ⟨output, cost⟩ := tail X hx.2.1 hx.2.2.2
  rw [output,cost] at res
  exact ⟨res.1, by omega⟩

theorem Trace.bound (path : Trace (D ++ V) u F q) (nd : (D ++ V).Nodup)
    (sub : D ++ V ⊆ List.range n) (ok : Correct u d h) (count : d = e + D.length)
    (he : 0 < e) (lt : e < V.length) (cover : Covered D V e F) :
    q + D.length + M V.length e ≤ h := by
  subst d
  exact cover_bound nd he lt path.pools cover (path.continuation sub ok)

/-- For a short tree on 3t+1 labels and t defectives, r deletions
permit at most 2r-1 tests. Up to 2r labels may have been removed
before making the partition. -/
theorem Trace.shifted (top : B t = 3*t-1) (path : Trace (D ++ V) u F q)
    (nd : (D ++ V).Nodup) (sub : D ++ V ⊆ List.range n)
    (ok : Correct u t (3*t-2)) (rpos : 1 ≤ D.length) (rlt : D.length < t)
    (large : 3*(t-D.length)+1 ≤ V.length) (cover : Covered D V (t-D.length) F) :
    q + 1 ≤ 2*D.length := by
  have cost := path.bound nd sub ok (by omega) (by omega) (by omega) cover
  have floor := earlier_floor top (by omega) (by omega) large
  omega

/-- For a short tree on 3t+2 labels and t+1 defectives, r≥2
deletions permit at most 2r-2 tests. The size condition allows
the removal of up to 2r-2 labels before making the partition. -/
theorem Trace.strict (top : B t = 3*t-1) (path : Trace (D ++ V) u F q)
    (nd : (D ++ V).Nodup) (sub : D ++ V ⊆ List.range n)
    (ok : Correct u (t+1) (3*t)) (rpos : 2 ≤ D.length) (rlt : D.length ≤ t)
    (large : 3*(t+1-D.length)+1 ≤ V.length) (cover : Covered D V (t+1-D.length) F) :
    q + 2 ≤ 2*D.length := by
  have cost := path.bound nd sub ok (by omega) (by omega) (by omega) cover
  have floor := earlier_floor top (by omega) (by omega) large
  omega

/-- The separate rank-one case. -/
theorem Trace.strict_one (ht : 1 ≤ t) (top : B t = 3*t-1)
    (path : Trace (D ++ V) u F q) (nd : (D ++ V).Nodup)
    (sub : D ++ V ⊆ List.range n) (ok : Correct u (t+1) (3*t))
    (one : D.length = 1) (large : 3*t-1 ≤ V.length) (cover : Covered D V t F) :
    q ≤ 1 := by
  have cost := path.bound nd sub ok (by omega) (by omega) (by omega) cover
  have base := M_eq_iff.mpr (B_spec ht).2.1
  have mono := monotone_M (l := B t) (m := V.length) (by omega) t
  omega

/-- An extra test is forced if the reduced problem lies two steps beyond
the equality line and the subsequent boundary is still at equality. -/
theorem Trace.high (he : 1 ≤ e) (high : B (e+1) = 3*(e+1))
    (path : Trace (D ++ V) u F q) (nd : (D ++ V).Nodup)
    (sub : D ++ V ⊆ List.range n) (ok : Correct u (e+D.length) h)
    (large : 3*e+2 ≤ V.length) (cover : Covered D V e F) :
    q + D.length + 3*e ≤ h := by
  have cost := path.bound nd sub ok rfl he (by omega) cover
  have upper := (B_bounds he).2
  have floor := Profile.next2 he
  have mono := monotone_M (l := B e+2) (m := V.length) (by omega) e
  omega

private theorem all_pairs_cover {a b : Nat} (nd : U.Nodup)
    (bu : b ∈ U) (ne : a ≠ b) (all : ∀ p ∈ F, a ∈ p ∧ b ∈ p) :
    Covered [a] (U.erase a) e F := by
  let c : Nat → Nat := fun i => if i = a then b else i
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    by_cases ia : i = a
    · simpa [c,ia] using (nd.mem_erase_iff.mpr ⟨ne.symm,bu⟩ : b ∈ U.erase a)
    · have h := (List.mem_cons.mp hi).resolve_left ia
      simpa [c,ia] using h
  · intro i hi
    exact if_neg (nd.mem_erase_iff.mp hi).1
  · intro p hp _
    exact ⟨a,(all _ hp).1,b,(all _ hp).2,ne,by simp [c]⟩

private theorem pool_subset (p : Pool n) : idx p.items ⊆ List.range n := by
  have s : idx p.items ⊆ List.range p.items.length := (List.filter_sublist ..).subset
  rwa [p.length_eq] at s

private theorem pool_nodup (p : Pool n) : (idx p.items).Nodup :=
  List.nodup_range.sublist (List.filter_sublist ..)

/-- If the root and its positive child share two labels, even the
positive-positive branch alone requires this total budget. -/
theorem overlap_bound {p w : Pool n} {no no' yes' : ORTree n} {a b : Nat}
    (ok : Correct (.ask p no (.ask w no' yes')) (e+1) h)
    (he : 0 < e) (lt : e+1 < n) (ne : a ≠ b)
    (ap : a ∈ idx p.items) (bp : b ∈ idx p.items)
    (aw : a ∈ idx w.items) (bw : b ∈ idx w.items) :
    3 + M (n-1) e ≤ h := by
  have au := pool_subset p ap
  have bu := pool_subset p bp
  let V := (List.range n).erase a
  let U := [a] ++ V
  have perm : (List.range n).Perm U := List.perm_cons_erase au
  let F := [restrictPool U p,restrictPool U w]
  have path : Trace U (.ask p no (.ask w no' yes')) F 2 := .hit (.hit (.nil _))
  have cover : Covered [a] V e F := by
    apply all_pairs_cover List.nodup_range bu ne
    intro r hr
    simp only [F,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨mem_restrictPool.mpr ⟨ap,perm.subset au⟩,
        mem_restrictPool.mpr ⟨bp,perm.subset bu⟩⟩
    · exact ⟨mem_restrictPool.mpr ⟨aw,perm.subset au⟩,
        mem_restrictPool.mpr ⟨bw,perm.subset bu⟩⟩
  have len : V.length = n-1 := by simp [V,List.length_erase_of_mem au]
  have cost := Trace.bound (D := [a]) (V := V) path
    (List.nodup_range.perm perm) perm.symm.subset ok rfl he (by omega) cover
  rw [len] at cost
  exact cost

/-- At most one label is shared by the first two tests on the
positive path of either tree at the proposed first failure. -/
theorem first_two {p w : Pool n} {no no' yes' : ORTree n} {a b : Nat}
    (ht : 2 ≤ t) (top : B t = 3*t-1)
    (choice : (n = 3*t+1 ∧ Correct (.ask p no (.ask w no' yes')) t (3*t-2)) ∨
      (n = 3*t+2 ∧ Correct (.ask p no (.ask w no' yes')) (t+1) (3*t)))
    (ap : a ∈ idx p.items) (bp : b ∈ idx p.items)
    (aw : a ∈ idx w.items) (bw : b ∈ idx w.items) : a = b := by
  apply Classical.byContradiction
  intro ne
  rcases choice with ⟨len,ok⟩ | ⟨len,ok⟩
  · have count : t = (t-1)+1 := by omega
    have ok' : Correct (.ask p no (.ask w no' yes')) ((t-1)+1) (3*t-2) := by
      rwa [← count]
    have cost := overlap_bound ok' (by omega) (by omega) ne ap bp aw bw
    have floor := earlier_floor (e := t-1) (m := n-1) top (by omega) (by omega) (by omega)
    omega
  · have cost := overlap_bound ok (by omega) (by omega) ne ap bp aw bw
    have base := Profile.next1 (d := t) (by omega)
    have mono := monotone_M (l := B t+1) (m := n-1) (by omega) t
    omega

private theorem negative_root {p : Pool n} {no yes : ORTree n}
    (ok : Correct (.ask p no yes) d h) (small : B d + (idx p.items).length ≤ n)
    (hd : 1 ≤ d) : B d ≤ h := by
  let V := avoid (List.range n) (idx p.items)
  have hv : V.Nodup := Single.avoid_nd List.nodup_range _
  have sub : V ⊆ List.range n := fun _ hi => (Single.in_avoid.mp hi).1
  have len : V.length = n - (idx p.items).length := by
    simpa using Single.avoid_len List.nodup_range (pool_nodup p) (pool_subset p)
  have path : Trace ([] ++ V) (.ask p no yes) [] 1 :=
    .miss (fun _ hi => (Single.in_avoid.mp hi).2) (.nil _)
  have lower := (B_bounds hd).1
  have cond : Covered [] V d [] := ⟨id,⟨fun _ hi => hi,fun _ _ => rfl⟩,by simp [MeetsBlocks]⟩
  have cost := Trace.bound (D := []) (V := V) path hv sub ok rfl hd (by omega) cond
  have base := M_eq_iff.mpr (B_spec hd).2.1
  have mono := monotone_M (l := B d) (m := V.length) (by omega) d
  omega

/-- The root of the shifted problem must be a large pool. -/
theorem shifted_root {p : Pool n} {no yes : ORTree n}
    (ht : 1 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+1)
    (ok : Correct (.ask p no yes) t (3*t-2)) : 3 ≤ (idx p.items).length := by
  apply Nat.le_of_not_gt
  intro small
  have bound := negative_root ok (by omega) ht
  omega

/-- A singleton root cannot work in the strict problem. -/
theorem strict_root {p : Pool n} {no yes : ORTree n}
    (step : B (t+1) = 3*t+1) (len : n = 3*t+2)
    (ok : Correct (.ask p no yes) (t+1) (3*t)) : 2 ≤ (idx p.items).length := by
  apply Nat.le_of_not_gt
  intro small
  have bound := negative_root ok (by omega) (by omega)
  omega

/-- A small second test must leave at most one item of the first
pool untested. This applies to the positive-negative branch. -/
theorem small_second {p w : Pool n} {no no' yes' : ORTree n}
    (ht : 2 ≤ t) (top : B t = 3*t-1)
    (choice : (n = 3*t+1 ∧ Correct (.ask p no (.ask w no' yes')) t (3*t-2)) ∨
      (n = 3*t+2 ∧ Correct (.ask p no (.ask w no' yes')) (t+1) (3*t)))
    (small : (idx w.items).length ≤ 2) {a b : Nat}
    (ap : a ∈ idx p.items) (bp : b ∈ idx p.items)
    (aw : a ∉ idx w.items) (bw : b ∉ idx w.items) : a = b := by
  apply Classical.byContradiction
  intro ne
  let U := avoid (List.range n) (idx w.items)
  let V := U.erase a
  have nd : U.Nodup := Single.avoid_nd List.nodup_range _
  have sub : U ⊆ List.range n := fun _ hi => (Single.in_avoid.mp hi).1
  have au : a ∈ U := Single.in_avoid.mpr ⟨pool_subset p ap,aw⟩
  have bu : b ∈ U := Single.in_avoid.mpr ⟨pool_subset p bp,bw⟩
  have perm : U.Perm ([a] ++ V) := List.perm_cons_erase au
  have total : U.length = n - (idx w.items).length := by
    simpa using Single.avoid_len List.nodup_range (pool_nodup w) (pool_subset w)
  have size : V.length = U.length-1 := List.length_erase_of_mem au
  let F := [restrictPool ([a] ++ V) p]
  have path : Trace ([a] ++ V) (.ask p no (.ask w no' yes')) F 2 :=
    .hit (.miss (fun _ hi => (Single.in_avoid.mp (perm.symm.subset hi)).2) (.nil _))
  have cover (e : Nat) : Covered [a] V e F := by
    apply all_pairs_cover nd bu ne
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    exact ⟨mem_restrictPool.mpr ⟨ap,perm.subset au⟩,mem_restrictPool.mpr ⟨bp,perm.subset bu⟩⟩
  have avail := perm.symm.subset.trans sub
  rcases choice with ⟨len,ok⟩ | ⟨len,ok⟩
  · have res := path.shifted top (nd.perm perm) avail ok (by simp) (by simp; omega)
      (by simp; omega) (cover _)
    simp at res
  · have res := path.strict_one (by omega) top (nd.perm perm) avail ok rfl (by omega) (cover _)
    omega

private theorem two_colors (p w : Pool n)
    (both : ∀ {a b}, a ∈ idx p.items → b ∈ idx p.items →
      a ∈ idx w.items → b ∈ idx w.items → a = b)
    (neither : ∀ {a b}, a ∈ idx p.items → b ∈ idx p.items →
      a ∉ idx w.items → b ∉ idx w.items → a = b) :
    (idx p.items).length ≤ 2 := by
  have bound (r : List Nat) (nd : r.Nodup) (sub : r ⊆ idx p.items) : r.length ≤ 2 := by
    cases r with
    | nil => simp
    | cons a r =>
      cases r with
      | nil => simp
      | cons b r =>
        cases r with
        | nil => simp
        | cons c r =>
          have ap := sub (List.mem_cons_self (a := a))
          have bp := sub (.tail _ List.mem_cons_self)
          have cp := sub (.tail _ (.tail _ List.mem_cons_self))
          have un := (List.nodup_cons.mp nd).1
          have vn := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
          have ab : a ≠ b := fun e => un (List.mem_cons.mpr (.inl e))
          have ac : a ≠ c := fun e => un (.tail _ (List.mem_cons.mpr (.inl e)))
          have bc : b ≠ c := fun e => vn (List.mem_cons.mpr (.inl e))
          exfalso
          by_cases aw : a ∈ idx w.items
          · have bw : b ∉ idx w.items := fun bw => ab (both ap bp aw bw)
            have cw : c ∉ idx w.items := fun cw => ac (both ap cp aw cw)
            exact bc (neither bp cp bw cw)
          · have bw : b ∈ idx w.items := Classical.byContradiction
              (fun bw => ab (neither ap bp aw bw))
            have cw : c ∈ idx w.items := Classical.byContradiction
              (fun cw => ac (neither ap cp aw cw))
            exact bc (both bp cp bw cw)
  exact bound _ (pool_nodup p) (List.Subset.refl _)

/-- Consequently a second test of size at most two requires a root
of size at most two. -/
theorem second_dichotomy {p w : Pool n} {no no' yes' : ORTree n}
    (ht : 2 ≤ t) (top : B t = 3*t-1)
    (choice : (n = 3*t+1 ∧ Correct (.ask p no (.ask w no' yes')) t (3*t-2)) ∨
      (n = 3*t+2 ∧ Correct (.ask p no (.ask w no' yes')) (t+1) (3*t))) :
    3 ≤ (idx w.items).length ∨ (idx p.items).length ≤ 2 := by
  by_cases small : (idx w.items).length ≤ 2
  case neg => exact .inl (by omega)
  right
  exact two_colors p w (first_two ht top choice) (small_second ht top choice small)

/-- In the shifted problem both initial tests on the positive path
are necessarily large, with at most one label in common. -/
theorem shifted_two {p w : Pool n} {no no' yes' : ORTree n}
    (ht : 2 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+1)
    (ok : Correct (.ask p no (.ask w no' yes')) t (3*t-2)) :
    3 ≤ (idx p.items).length ∧ 3 ≤ (idx w.items).length := by
  have size := shifted_root (by omega) top len ok
  have cases := second_dichotomy ht top (.inl ⟨len,ok⟩)
  exact ⟨size,by omega⟩

private theorem pair_in_pool {p : Pool n} (large : 2 ≤ (idx p.items).length) :
    ∃ a ∈ idx p.items, ∃ b ∈ idx p.items, a ≠ b := by
  have nd := pool_nodup p
  cases eq : idx p.items with
  | nil => simp [eq] at large
  | cons a r =>
    cases r with
    | nil => simp [eq] at large
    | cons b r =>
      rw [eq] at nd
      exact ⟨a,List.mem_cons_self,b,.tail _ List.mem_cons_self,
        fun e => (List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl e))⟩

/-- A three-step prefix of a strict tree cannot be covered by two
distinct pairs. The pairs may intersect. -/
theorem Trace.no_two_pairs {a b c z : Nat}
    (ht : 2 ≤ t) (top : B t = 3*t-1) (ok : Correct u (t+1) (3*t))
    (path : Trace U u F 3) (nd : U.Nodup) (sub : U ⊆ List.range n)
    (size : 3*t ≤ U.length)
    (au : a ∈ U) (bu : b ∈ U) (cu : c ∈ U) (zu : z ∈ U)
    (ab : a ≠ b) (cz : c ≠ z) (ca : c ≠ a) (cb : c ≠ b)
    (all : ∀ p ∈ F, (a ∈ p ∧ b ∈ p) ∨ (c ∈ p ∧ z ∈ p)) : False := by
  let V := (U.erase a).erase c
  let D := [a,c]
  have ce := (nd.mem_erase_iff).mpr ⟨ca,cu⟩
  have perm : U.Perm (D ++ V) :=
    (List.perm_cons_erase au).trans ((List.perm_cons_erase ce).cons a)
  have vl : V.length = U.length - 2 := by
    unfold V
    rw [List.length_erase_of_mem ce,List.length_erase_of_mem au]
    omega
  let f := fun i : Nat => if i = a then b else i
  let g := fun i : Nat => if i = c then f z else f i
  have f_ok (i : Nat) (iu : i ∈ U) (ic : i ≠ c) : f i ∈ V := by
    apply (nd.erase a).mem_erase_iff.mpr
    unfold f
    split
    · exact ⟨cb.symm,nd.mem_erase_iff.mpr ⟨ab.symm,bu⟩⟩
    · rename_i ia
      exact ⟨ic,nd.mem_erase_iff.mpr ⟨ia,iu⟩⟩
  have rep : Represents (D ++ V) V g := by
    constructor
    · intro i hi
      by_cases ic : i = c
      · simpa [g,ic] using f_ok z zu cz.symm
      · simpa [g,ic] using f_ok i (perm.symm.subset hi) ic
    · intro i hi
      obtain ⟨ic,ie⟩ := (nd.erase a).mem_erase_iff.mp hi
      simp [g,f,ic,(nd.mem_erase_iff.mp ie).1]
  have cover : Covered D V (t-1) F := by
    refine ⟨g,rep,?_⟩
    intro p hp _
    rcases all _ hp with ⟨ap,bp⟩ | ⟨cp,zp⟩
    · exact ⟨a,ap,b,bp,ab,by simp [g,f,ca.symm,cb.symm,ab.symm]⟩
    · exact ⟨c,cp,z,zp,cz,by simp [g]⟩
  have ps : ∀ p ∈ F, p.Nodup ∧ p ⊆ D ++ V :=
    fun p hp => ⟨(path.pools p hp).1,(path.pools p hp).2.trans perm.subset⟩
  have cont : Solve (3*t-3) (D ++ V) (t-1+D.length) F := by
    rw [show t-1+D.length = t+1 by simp [D]; omega]
    apply (path.continuation sub ok).mono
    intro X hx
    exact ⟨hx.1,hx.2.1.trans perm.symm.subset,hx.2.2⟩
  have cost := cover_bound (q := 3) (h := 3*t) (nd.perm perm)
    (by omega) (by omega) ps cover cont
  have floor := earlier_floor (m := V.length) (e := t-1) top (by omega) (by omega) (by omega)
  simp only [D,List.length_cons,List.length_nil] at cost
  omega

private theorem forbidden {a b c z : Nat} {p w : Pool n}
    (ht : 2 ≤ t) (top : B t = 3*t-1) (ok : Correct u (t+1) (3*t))
    (path : Trace U u F 3) (nd : U.Nodup) (sub : U ⊆ List.range n)
    (size : 3*t ≤ U.length)
    (overlap : ∀ {i j}, i ∈ idx p.items → j ∈ idx p.items →
      i ∈ idx w.items → j ∈ idx w.items → i = j)
    (ap : a ∈ idx p.items) (bp : b ∈ idx p.items)
    (cw : c ∈ idx w.items) (zw : z ∈ idx w.items)
    (au : a ∈ U) (bu : b ∈ U) (cu : c ∈ U) (zu : z ∈ U)
    (ab : a ≠ b) (cz : c ≠ z)
    (all : ∀ r ∈ F, (a ∈ r ∧ b ∈ r) ∨ (c ∈ r ∧ z ∈ r)) : False := by
  by_cases cp : c ∈ idx p.items
  · have zp : z ∉ idx p.items := fun zp => cz (overlap cp zp cw zw)
    exact path.no_two_pairs ht top ok nd sub size au bu zu cu ab cz.symm
      (fun e => zp (e ▸ ap)) (fun e => zp (e ▸ bp))
      (fun r hr => (all _ hr).imp_right And.symm)
  · exact path.no_two_pairs ht top ok nd sub size au bu cu zu ab cz
      (fun e => cp (e ▸ ap)) (fun e => cp (e ▸ bp)) all

/-- Once the first two pools have size at least two in the strict
problem, the third pool on the positive path cannot share two items
with either one. -/
theorem strict_overlap {p w s : Pool n} {u₁ u₂ u₃ v : ORTree n}
    (ht : 2 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+2)
    (ok : Correct (.ask p u₁ (.ask w u₂ (.ask s u₃ v))) (t+1) (3*t))
    (lp : 2 ≤ (idx p.items).length) (lw : 2 ≤ (idx w.items).length)
    {a b : Nat} (together : (a ∈ idx p.items ∧ b ∈ idx p.items) ∨
      (a ∈ idx w.items ∧ b ∈ idx w.items))
    (as' : a ∈ idx s.items) (bs : b ∈ idx s.items) : a = b := by
  apply Classical.byContradiction
  intro ne
  let U := List.range n
  let F := [restrictPool U p,restrictPool U w,restrictPool U s]
  have path : Trace U (.ask p u₁ (.ask w u₂ (.ask s u₃ v))) F 3 :=
    .hit (.hit (.hit (.nil _)))
  have ex : ∃ i ∈ idx p.items, ∃ j ∈ idx p.items,
      ∃ k ∈ idx w.items, ∃ l ∈ idx w.items, i ≠ j ∧ k ≠ l ∧
      ((i ∈ idx s.items ∧ j ∈ idx s.items) ∨ (k ∈ idx s.items ∧ l ∈ idx s.items)) := by
    cases together with
    | inl both =>
      obtain ⟨k,kw,l,lw,kl⟩ := pair_in_pool lw
      exact ⟨a,both.1,b,both.2,k,kw,l,lw,ne,kl,.inl ⟨as',bs⟩⟩
    | inr both =>
      obtain ⟨i,ip,j,jp,ij⟩ := pair_in_pool lp
      exact ⟨i,ip,j,jp,a,both.1,b,both.2,ij,ne,.inr ⟨as',bs⟩⟩
  obtain ⟨i,ip,j,jp,k,kw,l,lw,ij,kl,third⟩ := ex
  have iu := pool_subset p ip
  have ju := pool_subset p jp
  have ku := pool_subset w kw
  have lu := pool_subset w lw
  apply forbidden (p := p) (w := w) ht top ok path List.nodup_range (List.Subset.refl _)
    (by simp [U,len]) (first_two ht top (.inr ⟨len,ok⟩))
    ip jp kw lw iu ju ku lu ij kl
  intro r hr
  simp only [F,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inl ⟨mem_restrictPool.mpr ⟨ip,iu⟩,mem_restrictPool.mpr ⟨jp,ju⟩⟩
  · exact .inr ⟨mem_restrictPool.mpr ⟨kw,ku⟩,mem_restrictPool.mpr ⟨lw,lu⟩⟩
  · simpa only [mem_restrictPool,U,iu,ju,ku,lu,and_true] using third

private theorem outside_two {p w : Pool n} (large : 3 ≤ (idx p.items).length)
    (overlap : ∀ {a b}, a ∈ idx p.items → b ∈ idx p.items →
      a ∈ idx w.items → b ∈ idx w.items → a = b) :
    ∃ a ∈ idx p.items, ∃ b ∈ idx p.items, a ≠ b ∧ a ∉ idx w.items ∧ b ∉ idx w.items := by
  apply Classical.byContradiction
  intro avoid
  suffices (idx p.items).length ≤ 2 by omega
  apply two_colors p w overlap
  intro a b ap bp aw bw
  exact Classical.byContradiction (fun ab => avoid ⟨a,ap,b,bp,ab,aw,bw⟩)

/-- A large root forces three large tests in succession along the
positive path of the strict problem. -/
theorem strict_three {p w s : Pool n} {u₁ u₂ u₃ v : ORTree n}
    (ht : 2 ≤ t) (top : B t = 3*t-1) (len : n = 3*t+2)
    (ok : Correct (.ask p u₁ (.ask w u₂ (.ask s u₃ v))) (t+1) (3*t))
    (lp : 3 ≤ (idx p.items).length) :
    3 ≤ (idx w.items).length ∧ 3 ≤ (idx s.items).length := by
  have lw := (second_dichotomy ht top (.inr ⟨len,ok⟩)).resolve_right (by omega)
  refine ⟨lw,?_⟩
  apply Nat.le_of_not_gt
  intro small
  have overlap := @strict_overlap n t p w s u₁ u₂ u₃ v ht top len ok (by omega) (by omega)
  obtain ⟨a,ap,b,bp,ab,as',bs⟩ := outside_two (w := s) lp
    (fun ip jp => overlap (.inl ⟨ip,jp⟩))
  obtain ⟨c,cw,z,zw,cz,cs,zs⟩ := outside_two (w := s) lw
    (fun iw jw => overlap (.inr ⟨iw,jw⟩))
  let U := avoid (List.range n) (idx s.items)
  have nd : U.Nodup := Single.avoid_nd List.nodup_range _
  have sub : U ⊆ List.range n := fun _ hi => (Single.in_avoid.mp hi).1
  have au : a ∈ U := Single.in_avoid.mpr ⟨pool_subset p ap,as'⟩
  have bu : b ∈ U := Single.in_avoid.mpr ⟨pool_subset p bp,bs⟩
  have cu : c ∈ U := Single.in_avoid.mpr ⟨pool_subset w cw,cs⟩
  have zu : z ∈ U := Single.in_avoid.mpr ⟨pool_subset w zw,zs⟩
  have total : U.length = n - (idx s.items).length := by
    simpa using Single.avoid_len List.nodup_range (pool_nodup s) (pool_subset s)
  let F := [restrictPool U p,restrictPool U w]
  have path : Trace U (.ask p u₁ (.ask w u₂ (.ask s u₃ v))) F 3 :=
    .hit (.hit (.miss (fun _ hi => (Single.in_avoid.mp hi).2) (.nil _)))
  apply forbidden (p := p) (w := w) ht top ok path nd sub (by omega)
    (first_two ht top (.inr ⟨len,ok⟩)) ap bp cw zw au bu cu zu ab cz
  intro r hr
  simp only [F,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact .inl ⟨mem_restrictPool.mpr ⟨ap,au⟩,mem_restrictPool.mpr ⟨bp,bu⟩⟩
  · exact .inr ⟨mem_restrictPool.mpr ⟨cw,cu⟩,mem_restrictPool.mpr ⟨zw,zu⟩⟩

#print axioms Trace.no_two_pairs
#print axioms strict_overlap
#print axioms strict_three
#print axioms shifted_root
#print axioms strict_root
#print axioms small_second
#print axioms second_dichotomy
#print axioms shifted_two
#print axioms earlier_floor
#print axioms Trace.continuation
#print axioms Trace.bound
#print axioms Trace.shifted
#print axioms Trace.strict
#print axioms Trace.strict_one
#print axioms Trace.high
#print axioms overlap_bound
#print axioms first_two

end HHW.Star
