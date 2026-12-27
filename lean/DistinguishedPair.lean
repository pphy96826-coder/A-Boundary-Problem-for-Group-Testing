import BoundaryRule
import TwoGood
import PairGraph

/-!
# One distinguished pair that cannot be entirely defective

The promise is that a or b is good. With d+1 defectives (d ≥ 1) and
at least two good items, the last size at which individual testing is
optimal is exactly two more than the ordinary boundary at d defectives.
The very next size admits a pair opening but no singleton opening.
-/

namespace HHW.DistinguishedPair
open Lower

variable {U V X Y q : List Nat} {P Q : List Nat → Prop}
  {a b x y r h d m n g : Nat}

/-- The defectives form a d-set that does not contain both a and b. -/
def Family (U : List Nat) (d a b : Nat) (X : List Nat) : Prop :=
  Valid U d [] X ∧ ¬ (a ∈ X ∧ b ∈ X)

/-- The two subtrees of a strategy with prescribed first test q. -/
def Opens (h : Nat) (P : List Nat → Prop) (q : List Nat) : Prop :=
  Tree h (fun X => P X ∧ ¬ Touch q X) ∧ Tree h (fun X => P X ∧ Touch q X)

/-- The set of labels other than x and y. -/
private def rest (U : List Nat) (x y : Nat) := (U.erase x).erase y

private theorem mem_rest (nd : U.Nodup) : r ∈ rest U x y ↔ r ∈ U ∧ r ≠ x ∧ r ≠ y := by
  simp only [rest, (nd.erase x).mem_erase_iff, nd.mem_erase_iff]
  constructor <;> rintro ⟨i,j,k⟩ <;> exact ⟨k,j,i⟩

private theorem len_rest (nd : U.Nodup) (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
    (rest U x y).length = U.length - 2 := by
  have hy' := nd.mem_erase_iff.mpr ⟨ne.symm,hy⟩
  rw [rest,List.length_erase_of_mem hy',List.length_erase_of_mem hx]
  omega

private theorem two_good (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (sz : U.length = d+3) (t : Tree h (Family U (d+1) a b)) : U.length ≤ h+1 := by
  let c (i : Nat) : Nat := if i = a then 0 else if i = b then 1 else 2
  have third : ∃ k ∈ U, k ≠ a ∧ k ≠ b := by
    apply Classical.byContradiction
    intro bad
    have sub : U ⊆ [a,b] := by
      intro k hk
      by_cases ka : k = a
      · simp [ka]
      by_cases kb : k = b
      · simp [kb]
      exact False.elim (bad ⟨k,hk,ka,kb⟩)
    have low : U.length ≤ 2 := nd.length_le_of_subset sub
    omega
  obtain ⟨k,hk,ka,kb⟩ := third
  have three : TwoGood.ThreeColors U c :=
    ⟨a,ha,b,hb,k,hk,by simp [c,ne.symm,ka,kb]⟩
  apply TwoGood.lower_three t nd (List.Subset.refl _) three
  intro i hi j hj ij
  have diff : i ≠ j := fun e => ij (congrArg c e)
  have nx : (TwoGood.bad U i j).Nodup := List.Pairwise.filter _ nd
  have per : (TwoGood.bad U i j).Perm (rest U i j) :=
    (List.perm_ext_iff_of_nodup nx ((nd.erase i).erase j)).mpr
      (fun _ => TwoGood.mem_bad.trans (mem_rest nd).symm)
  refine ⟨⟨nx,fun _ m => (TwoGood.mem_bad.mp m).1,?_,by simp⟩,?_⟩
  · rw [per.length_eq,len_rest nd hi hj diff]
    omega
  · rintro ⟨am,bm⟩
    obtain ⟨_,ai,aj⟩ := TwoGood.mem_bad.mp am
    obtain ⟨_,bi,bj⟩ := TwoGood.mem_bad.mp bm
    exact ij (by simp [c,ai.symm,aj.symm,bi.symm,bj.symm])

/-! ## The positive branch of any nonsingleton test -/

/-- Compress a tested pair. If the pair is ab, its representative is
    absent from the projected universe and is always good. Otherwise
    use a distinguished label outside the tested pair as representative.
    Its original physical location is then fixed good in all lifts. -/
private theorem project (nd : U.Nodup) (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y)
    (xq : x ∈ q) (yq : y ∈ q)
    (choice : (x = a ∧ y = b ∧ r = b) ∨ ((r = a ∨ r = b) ∧ r ≠ x ∧ r ≠ y))
    (t : Tree h (fun Y => Family U (d+1) a b Y ∧ Touch q Y)) :
    Solvable (U.length-2) d (h-1) := by
  let W := rest U x y
  have nw : W.Nodup := (nd.erase x).erase y
  have nc : [x,y].Nodup := by simp [ne]
  have clean : ∀ X, Valid W d [] X → Clique.Clean r [x,y] X := by
    intro X val
    refine ⟨val.1,?_⟩
    intro i hi ix
    obtain ⟨_,ine,jne⟩ := (mem_rest nd).mp (val.2.1 ix)
    simp [ine,jne] at hi
  have lift : Clique.Lifts [x,y] r (Valid W d [])
      (fun Y => Family U (d+1) a b Y ∧ Touch q Y) := by
    intro X val c hc Y real
    have cl := clean X val
    refine ⟨⟨⟨real.1,?_,?_,by simp⟩,?_⟩,?_⟩
    · intro i iy
      rcases (real.2 i).mp iy with ⟨ix,_⟩ | ⟨ic,_⟩
      · exact ((mem_rest nd).mp (val.2.1 ix)).1
      · simp at ic
        rcases ic with rfl | rfl <;> assumption
    · rw [real.length nc cl hc,val.2.2.1]
      rfl
    · rintro ⟨ay,by'⟩
      rcases choice with ⟨rfl,rfl,rfl⟩ | ⟨rr,rx,ry⟩
      · have cy : c ∈ Y := by
          simp at hc
          rcases hc with rfl | rfl <;> assumption
        exact ((mem_rest nd).mp (val.2.1 ((real.status cl hc).mp cy))).2.2 rfl
      · have ry' : r ∈ Y := by rcases rr with rfl | rfl <;> assumption
        simp [real.2,rx,ry] at ry'
    · by_cases xc : x = c
      · exact ⟨y,(real.2 _).mpr (.inr ⟨by simp,.inl (by omega)⟩),yq⟩
      · exact ⟨x,(real.2 _).mpr (.inr ⟨by simp,.inl xc⟩),xq⟩
  have comp := (Clique.compress t nc (by simp) clean (Pair.valid_closed (by simp)) lift).1
  rw [← len_rest nd hx hy ne]
  exact (PairGraph.solve_iff nw).mp comp

theorem positive (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (hx : x ∈ U) (hy : y ∈ U) (diff : x ≠ y) (xq : x ∈ q) (yq : y ∈ q)
    (t : Tree h (fun Y => Family U (d+1) a b Y ∧ Touch q Y)) :
    Solvable (U.length-2) d (h-1) := by
  by_cases aq : a ∈ q
  · by_cases bq : b ∈ q
    · exact project (r := b) nd ha hb ne aq bq (.inl ⟨rfl,rfl,rfl⟩) t
    · exact project (r := b) nd hx hy diff xq yq
        (.inr ⟨.inr rfl,fun e => bq (e.symm ▸ xq),fun e => bq (e.symm ▸ yq)⟩) t
  · exact project (r := a) nd hx hy diff xq yq
      (.inr ⟨.inl rfl,fun e => aq (e.symm ▸ xq),fun e => aq (e.symm ▸ yq)⟩) t

/-! ## Lower bound, including the singleton cases -/

/-- Fixing a distinguished item good gives an unrestricted layer. -/
private theorem single_lower (nd : U.Nodup) (hx : x ∈ U) (dist : x = a ∨ x = b)
    (hd : 1 ≤ d) (cur : Last m d) (size : d+3 ≤ U.length) (top : U.length ≤ m+3)
    (t : Tree h P) (cov : ∀ X, Family U (d+1) a b X → x ∉ X → P X) :
    U.length ≤ h+2 := by
  have solve : Solve h (U.erase x) (d+1) [] := by
    apply t.mono
    intro X val
    have out : x ∉ X := fun ix => nd.not_mem_erase (val.2.1 ix)
    apply cov _ _ out
    refine ⟨⟨val.1,val.2.1.trans List.erase_subset,val.2.2⟩,?_⟩
    rintro ⟨am,bm⟩
    rcases dist with rfl | rfl <;> contradiction
  have s := (PairGraph.solve_iff (nd.erase x)).mp solve
  rw [List.length_erase_of_mem hx] at s
  obtain ⟨k,nxt⟩ := exists_last (d+1) (by omega)
  have gr := cur.growth nxt hd (by omega)
  have opt := (nxt.iff (by omega : d+1 < U.length-1)).mpr (by omega)
  exact Nat.le_of_not_gt (fun lt => opt.2 h (by omega) s)

/-- When the ordinary problem on n−2 items is hard, the promised
    problem on n items is hard against arbitrary adaptive OR queries. -/
theorem lower (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (hd : 1 ≤ d) (cur : Last m d) (size : d+3 ≤ U.length) (top : U.length ≤ m+2)
    (t : Tree h P) (cov : ∀ X, Family U (d+1) a b X → P X) : U.length ≤ h+1 := by
  induction t generalizing U with
  | leaf one =>
    have le := single_lower nd ha (.inl rfl) hd cur size (by omega)
      (Tree.leaf (h := 0) one) (fun X hx _ => cov X hx)
    omega
  | @ask h P q no yes ih₀ _ =>
    by_cases small : U.length = d+3
    · exact two_good nd ha hb ne small ((Tree.ask q no yes).mono cov)
    by_cases hit : ∃ x ∈ q, x ∈ U
    · obtain ⟨x,xq,hx⟩ := hit
      by_cases more : ∃ y ∈ q, y ∈ U ∧ x ≠ y
      · obtain ⟨y,yq,hy,diff⟩ := more
        have s := positive nd ha hb ne hx hy diff xq yq
          (yes.mono (fun X hx => ⟨cov X hx.1,hx.2⟩))
        have opt := (cur.iff (by omega : d < U.length-2)).mpr (by omega)
        exact Nat.le_of_not_gt (fun lt => opt.2 _ (by omega) s)
      · have miss : ∀ X, Family U (d+1) a b X → x ∉ X → P X ∧ ¬ Touch q X := by
          intro X val out
          refine ⟨cov X val,?_⟩
          rintro ⟨i,ix,iq⟩
          exact more ⟨i,iq,val.1.2.1 ix,fun e => out (e.symm ▸ ix)⟩
        by_cases dist : x = a ∨ x = b
        · have le := single_lower nd hx dist hd cur size (by omega) no miss
          omega
        · have len := List.length_erase_of_mem hx
          have ha' := nd.mem_erase_iff.mpr ⟨(by omega : a ≠ x),ha⟩
          have hb' := nd.mem_erase_iff.mpr ⟨(by omega : b ≠ x),hb⟩
          have le := ih₀ (nd.erase x) ha' hb' (by omega) (by omega) (by
            intro X val
            exact miss X ⟨⟨val.1.1,val.1.2.1.trans List.erase_subset,val.1.2.2⟩,val.2⟩
              (fun ix => nd.not_mem_erase (val.1.2.1 ix)))
          omega
    · have le := ih₀ nd ha hb size top (by
        intro X val
        refine ⟨cov X val,?_⟩
        rintro ⟨i,ix,iq⟩
        exact hit ⟨i,iq,val.1.2.1 ix⟩)
      omega

/-- One size beyond the promised boundary. For every singleton test
    even its negative branch alone costs at least n−2. -/
theorem no_singleton (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (hd : 1 ≤ d) (cur : Last m d) (size : U.length = m+3)
    (hx : x ∈ U) (t : Tree h (fun X => Family U (d+1) a b X ∧ ¬ Touch [x] X)) :
    U.length ≤ h+2 := by
  have dm := cur.1
  have miss : ∀ X, Family U (d+1) a b X → x ∉ X →
      Family U (d+1) a b X ∧ ¬ Touch [x] X :=
    fun _ val out => ⟨val,by simp [Touch,out]⟩
  by_cases dist : x = a ∨ x = b
  · exact single_lower nd hx dist hd cur (by omega) (by omega) t miss
  · have len := List.length_erase_of_mem hx
    have ha' := nd.mem_erase_iff.mpr ⟨(by omega : a ≠ x),ha⟩
    have hb' := nd.mem_erase_iff.mpr ⟨(by omega : b ≠ x),hb⟩
    have le := lower (nd.erase x) ha' hb' ne hd cur (by omega) (by omega) t (by
      intro X val
      exact miss X ⟨⟨val.1.1,val.1.2.1.trans List.erase_subset,val.1.2.2⟩,val.2⟩
        (fun ix => nd.not_mem_erase (val.1.2.1 ix)))
    omega

/-! ## Explicit upper bound -/
private theorem fixed {P Q : List Nat → Prop} (t : Tree h Q)
    (ok : ∀ X, P X → X.Nodup ∧ x ∈ X ∧ Q (X.erase x)) : Tree h P := by
  apply Clique.transfer (fun X => X.erase x) t (fun X hx => (ok X hx).2.2)
  · intro X Y hx hy per
    obtain ⟨nx,xx,_⟩ := ok X hx
    obtain ⟨ny,xy,_⟩ := ok Y hy
    apply (List.perm_ext_iff_of_nodup nx ny).mpr
    intro i
    by_cases e : i = x
    · subst i
      exact iff_of_true xx xy
    · simpa [nx.mem_erase_iff,ny.mem_erase_iff,e] using per.mem_iff (a := i)
  · intro q
    refine ⟨q.filter (fun i => i ≠ x),?_⟩
    intro X hx
    simp only [Touch,(ok X hx).1.mem_erase_iff,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨i,⟨ne,m⟩,iq⟩
      exact ⟨i,m,iq,ne⟩
    · rintro ⟨i,m,iq,ne⟩
      exact ⟨i,⟨ne,m⟩,iq⟩

private theorem pair_miss (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (val : ∀ X, P X → Valid U d [] X) :
    Tree (U.length-3) (fun X => P X ∧ ¬ Touch [a,b] X) := by
  have t := (PairGraph.solve_iff ((nd.erase a).erase b)).mpr
    (individual (rest U a b).length d)
  rw [len_rest nd ha hb ne,show U.length-2-1 = U.length-3 by omega] at t
  apply Tree.mono t
  rintro X ⟨px,miss⟩
  have v := val X px
  refine ⟨v.1,?_,v.2.2⟩
  intro i ix
  exact (mem_rest nd).mpr ⟨v.2.1 ix,fun e => miss ⟨i,ix,by simp [e]⟩,
    fun e => miss ⟨i,ix,by simp [e]⟩⟩

/-- The promised pair is a valid opening as soon as the n−2 problem
    with one fewer defective saves a test. -/
theorem opens_pair (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (sz : 4 ≤ U.length) (s : Solvable (U.length-2) d (U.length-4)) :
    Opens (U.length-3) (Family U (d+1) a b) [a,b] := by
  refine ⟨pair_miss nd ha hb ne (fun _ v => v.1),?_⟩
  rw [show U.length-3 = U.length-4+1 by omega]
  rw [← len_rest nd ha hb ne] at s
  have t : Solve (U.length-4) (rest U a b) d [] :=
    (PairGraph.solve_iff ((nd.erase a).erase b)).mpr s
  apply Tree.ask [a]
  · apply fixed (x := b) t
    rintro X ⟨⟨⟨v,_⟩,hit⟩,miss⟩
    have out : a ∉ X := by simpa [Touch] using miss
    have inside : b ∈ X := by
      obtain ⟨i,ix,iq⟩ := hit
      simp at iq
      rcases iq with rfl | rfl <;> first | contradiction | assumption
    refine ⟨v.1,inside,v.1.erase b,?_,?_,by simp⟩
    · intro i m
      obtain ⟨ib,ix⟩ := v.1.mem_erase_iff.mp m
      exact (mem_rest nd).mpr ⟨v.2.1 ix,fun e => out (e ▸ ix),ib⟩
    · rw [List.length_erase_of_mem inside,v.2.2.1]
      omega
  · apply fixed (x := a) t
    rintro X ⟨⟨⟨v,forbid⟩,_⟩,hit⟩
    have inside : a ∈ X := by simpa [Touch] using hit
    have out : b ∉ X := fun m => forbid ⟨inside,m⟩
    refine ⟨v.1,inside,v.1.erase a,?_,?_,by simp⟩
    · intro i m
      obtain ⟨ia,ix⟩ := v.1.mem_erase_iff.mp m
      exact (mem_rest nd).mpr ⟨v.2.1 ix,ia,fun e => out (e ▸ ix)⟩
    · rw [List.length_erase_of_mem inside,v.2.2.1]
      omega

theorem Opens.tree (t : Opens h P q) : Tree (h+1) P := .ask q t.1 t.2

/-- An exact reduction at the budget of one saved test. -/
theorem boundary_iff (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (hd : 1 ≤ d) (size : d+3 ≤ U.length) :
    Tree (U.length-2) (Family U (d+1) a b) ↔
      Solvable (U.length-2) d (U.length-4) := by
  constructor
  · intro t
    obtain ⟨m,cur⟩ := exists_last d hd
    apply Classical.byContradiction
    intro no
    have opt : IndividualOptimal (U.length-2) d := by
      apply (HHW.individual_iff (by omega)).mpr
      rwa [show U.length-2-2 = U.length-4 by omega]
    have top := (cur.iff (by omega : d < U.length-2)).mp opt
    have le := lower nd ha hb ne hd cur size (by omega) t (fun _ v => v)
    omega
  · intro s
    have t := (opens_pair nd ha hb ne (by omega) s).tree
    rwa [show U.length-3+1 = U.length-2 by omega] at t

/-- The exact boundary for the promise is B(d)+2 at d+1 defectives. -/
theorem individual_iff (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (hd : 1 ≤ d) (cur : Last m d) (size : d+3 ≤ U.length) :
    (Tree (U.length-1) (Family U (d+1) a b) ∧
      ∀ h < U.length-1, ¬ Tree h (Family U (d+1) a b)) ↔ U.length ≤ m+2 := by
  constructor
  · rintro ⟨_,minim⟩
    have no := mt (boundary_iff nd ha hb ne hd size).mpr
      (minim (U.length-2) (by omega))
    have opt : IndividualOptimal (U.length-2) d := by
      apply (HHW.individual_iff (by omega)).mpr
      rwa [show U.length-2-2 = U.length-4 by omega]
    have := (cur.iff (by omega : d < U.length-2)).mp opt
    omega
  · intro top
    refine ⟨Tree.mono ((PairGraph.solve_iff nd).mpr (individual _ (d+1)))
      (fun X hx => hx.1),?_⟩
    intro h lt t
    have := lower nd ha hb ne hd cur size top t (fun _ v => v)
    omega

/-! ## Realization using only known positive pools -/

private def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | i :: U => subsets U ++ (subsets U).map (i :: ·)

private theorem filter_mem (U : List Nat) (p : Nat → Bool) :
    U.filter p ∈ subsets U := by
  induction U with
  | nil => exact .head _
  | cons i U ih =>
    rw [subsets]
    apply List.mem_append.mpr
    by_cases m : p i = true
    · rw [List.filter_cons_of_pos m]
      exact .inr (List.mem_map_of_mem ih)
    · rw [List.filter_cons_of_neg m]
      exact .inl ih

/-- All g-sets outside ab are known positive. -/
def pools (U : List Nat) (g a b : Nat) :=
  (subsets U).filter (fun q =>
    decide (q.Nodup ∧ q ⊆ U ∧ q.length = g ∧ a ∉ q ∧ b ∉ q))

theorem pool_size (hq : q ∈ pools U g a b) :
    q.Nodup ∧ q ⊆ U ∧ q.length = g ∧ a ∉ q ∧ b ∉ q :=
  of_decide_eq_true (List.mem_filter.mp hq).2

private theorem complement (nd : U.Nodup) (nx : X.Nodup) (sx : X ⊆ U) :
    (U.filter (fun i => !decide (i ∈ X))).length + X.length = U.length := by
  let f (i : Nat) := decide (i ∈ X)
  have per : (U.filter f).Perm X := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ nd) nx).mpr
    intro i
    simp only [List.mem_filter,f,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sx h,h⟩⟩
  have e := (List.filter_append_perm f U).length_eq
  rw [List.length_append,per.length_eq] at e
  rw [Nat.add_comm]
  exact e

theorem pools_iff (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (size : U.length = d+g) :
    Valid U d (pools U g a b) X ↔ Family U d a b X := by
  constructor
  · rintro ⟨nx,sx,lx,ok⟩
    refine ⟨⟨nx,sx,lx,by simp⟩,?_⟩
    rintro ⟨ax,bx⟩
    let f (i : Nat) := !decide (i ∈ X)
    have len : (U.filter f).length = g := by
      have le := complement nd nx sx
      unfold f
      omega
    have mem : U.filter f ∈ pools U g a b := by
      apply List.mem_filter.mpr
      refine ⟨filter_mem U f,decide_eq_true ⟨List.Pairwise.filter _ nd,
        (List.filter_sublist ..).subset,len,?_,?_⟩⟩
      · simp [f,ax]
      · simp [f,bx]
    obtain ⟨i,ix,iq⟩ := ok _ mem
    simp [f,ix] at iq
  · rintro ⟨⟨nx,sx,lx,_⟩,forbid⟩
    refine ⟨nx,sx,lx,?_⟩
    intro q hq
    obtain ⟨nq,sq,lq,aq,bq⟩ := pool_size hq
    apply Classical.byContradiction
    intro miss
    have dis : (X ++ q).Nodup := List.nodup_append.mpr
      ⟨nx,nq,fun i ix j jq e => miss ⟨i,ix,e.symm ▸ jq⟩⟩
    have sub : X ++ q ⊆ U := fun _ m =>
      (List.mem_append.mp m).elim (fun h => sx h) (fun h => sq h)
    have inside : ∀ i ∈ U, i ∉ q → i ∈ X := by
      intro i hi out
      apply Classical.byContradiction
      intro no
      have extra : (i :: (X ++ q)).Nodup :=
        List.nodup_cons.mpr ⟨by simp [no,out],dis⟩
      have le := extra.length_le_of_subset (List.cons_subset.mpr ⟨hi,sub⟩)
      rw [List.length_cons,List.length_append] at le
      omega
    exact forbid ⟨inside a ha aq,inside b hb bq⟩

/-! ## Every good count from four on -/

/-- A pair opens a tree of height n−2. After any singleton test,
    the negative branch alone still requires n−2 tests. -/
def NeedsPool (U : List Nat) (P : List Nat → Prop) : Prop :=
  (∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ Opens (U.length-3) P [a,b]) ∧
  ∀ x ∈ U, ∀ h, Tree h (fun X => P X ∧ ¬ Touch [x] X) → U.length ≤ h+2

theorem NeedsPool.optimal (hp : NeedsPool U P) (sz : 3 ≤ U.length) :
    Tree (U.length-2) P ∧ ∀ h < U.length-2, ¬ Tree h P := by
  obtain ⟨a,ha,b,_,_,o⟩ := hp.1
  have t := o.tree
  rw [show U.length-3+1 = U.length-2 by omega] at t
  refine ⟨t,?_⟩
  intro h lt small
  have := hp.2 a ha h (small.mono (fun _ v => v.1))
  omega

theorem NeedsPool.no_open (hp : NeedsPool U P) (sz : 3 ≤ U.length) (hx : x ∈ U) :
    ¬ Opens (U.length-3) P [x] := by
  intro t
  have := hp.2 x hx _ t.1
  omega

/-- At the first saving for the promised problem, the pair ab
    realizes the optimum and every singleton is suboptimal. -/
theorem after (nd : U.Nodup) (ha : a ∈ U) (hb : b ∈ U) (ne : a ≠ b)
    (hd : 1 ≤ d) (cur : Last m d) (size : U.length = m+3) :
    Opens (U.length-3) (Family U (d+1) a b) [a,b] ∧
    NeedsPool U (Family U (d+1) a b) := by
  have dm := cur.1
  have s : Solvable (U.length-2) d (U.length-4) := by
    rw [show U.length-2 = m+1 by omega,show U.length-4 = m-1 by omega]
    exact cur.after.1
  have o := opens_pair nd ha hb ne (by omega) s
  exact ⟨o,⟨a,ha,b,hb,ne,o⟩,fun _ hx _ => no_singleton nd ha hb ne hd cur size hx⟩

/-- If singleton openings fail, any saving can be realized by
    shrinking the first pool to two of its active labels. -/
theorem normalize (nd : U.Nodup) (ha : a ∈ U) (sz : 3 ≤ U.length)
    (val : ∀ X, P X → Valid U d [] X) (t : Tree (U.length-2) P)
    (bad : ∀ x ∈ U, ∀ h, Tree h (fun X => P X ∧ ¬ Touch [x] X) → U.length ≤ h+2) :
    NeedsPool U P := by
  refine ⟨?_,bad⟩
  rw [show U.length-2 = U.length-3+1 by omega] at t
  cases t with
  | leaf one =>
    have le := bad a ha 0 (.leaf (fun _ _ v w => one _ _ v.1 w.1))
    omega
  | ask q no yes =>
    by_cases hit : ∃ x ∈ q, x ∈ U
    · obtain ⟨x,xq,hx⟩ := hit
      by_cases more : ∃ y ∈ q, y ∈ U ∧ x ≠ y
      · obtain ⟨y,yq,hy,diff⟩ := more
        refine ⟨x,hx,y,hy,diff,pair_miss nd hx hy diff val,?_⟩
        apply yes.mono
        rintro X ⟨v,i,ix,iq⟩
        refine ⟨v,i,ix,?_⟩
        simp at iq
        rcases iq with rfl | rfl <;> assumption
      · have le := bad x hx _ (no.mono (by
          rintro X ⟨v,miss⟩
          refine ⟨v,?_⟩
          rintro ⟨i,ix,iq⟩
          exact more ⟨i,iq,(val X v).2.1 ix,fun e => miss ⟨i,ix,by simp [e]⟩⟩))
        omega
    · have le := bad a ha _ (no.mono (by
        rintro X ⟨v,_⟩
        refine ⟨v,?_⟩
        rintro ⟨i,ix,iq⟩
        exact hit ⟨i,iq,(val X v).2.1 ix⟩))
      omega

/-- The first saving in the ordinary model also needs pooling. -/
theorem ordinary_after (nd : U.Nodup) (ha : a ∈ U) (hd : 1 ≤ d)
    (cur : Last m d) (size : U.length = m+1) : NeedsPool U (Valid U d []) := by
  have dm := cur.1
  have s : Solvable U.length d (U.length-2) := by
    rw [size,show m+1-2 = m-1 by omega]
    exact cur.after.1
  apply normalize nd ha (by omega) (fun _ v => v) ((PairGraph.solve_iff nd).mpr s)
  intro x hx h t
  have sol : Solve h (U.erase x) d [] := by
    apply t.mono
    intro X v
    have out : x ∉ X := fun ix => nd.not_mem_erase (v.2.1 ix)
    exact ⟨⟨v.1,v.2.1.trans List.erase_subset,v.2.2⟩,by simp [Touch,out]⟩
  have dec := (PairGraph.solve_iff (nd.erase x)).mp sol
  rw [List.length_erase_of_mem hx,show U.length-1 = m by omega] at dec
  exact Nat.le_of_not_gt (fun lt => cur.2.1.2 h (by omega) dec)

/-- The successive values B(d)+1−d start at three and increase by
    either one or two. The promised family supplies the intervening values. -/
theorem bracket (hg : 3 ≤ g) :
    ∃ d m, 1 ≤ d ∧ Last m d ∧ (m+1 = d+g ∨ m+2 = d+g) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hg
  clear hg
  induction k with
  | zero => exact ⟨1,3,by decide,last_one,.inl rfl⟩
  | succ k ih =>
    obtain ⟨d,m,hd,cur,e | e⟩ := ih
    · exact ⟨d,m,hd,cur,.inr (by omega)⟩
    · obtain ⟨u,nxt⟩ := exists_last (d+1) (by omega)
      have := cur.growth nxt hd (by omega)
      exact ⟨d+1,u,by omega,nxt,by omega⟩

/-- For every g ≥ 4, some instance with at least two defectives and
    exactly g good items needs a nonsingleton opening at height n−2.
    Known positive pools, if needed, all have exactly g labels. -/
theorem every_good_count (hg : 4 ≤ g) :
    ∃ d, 2 ≤ d ∧ ∀ U : List Nat, U.Nodup → U.length = d+g →
      ∃ R : List (List Nat),
        (∀ q ∈ R, q.Nodup ∧ q ⊆ U ∧ q.length = g) ∧ NeedsPool U (Valid U d R) := by
  obtain ⟨d,m,hd,cur,e | e⟩ := bracket (g := g) (by omega)
  · have := cur.bounds hd
    refine ⟨d,by omega,?_⟩
    intro U nd sz
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < U.length))
    exact ⟨[],by simp,ordinary_after nd ha hd cur (by omega)⟩
  · refine ⟨d+1,by omega,?_⟩
    intro U nd sz
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < U.length))
    have len := List.length_erase_of_mem ha
    obtain ⟨b,hb'⟩ := List.exists_mem_of_ne_nil _
      (List.ne_nil_of_length_pos (by omega : 0 < (U.erase a).length))
    obtain ⟨ba,hb⟩ := nd.mem_erase_iff.mp hb'
    refine ⟨pools U g a b,?_,?_⟩
    · intro q hq
      obtain ⟨nq,sq,lq,_⟩ := pool_size hq
      exact ⟨nq,sq,lq⟩
    · have eq : Valid U (d+1) (pools U g a b) = Family U (d+1) a b :=
        funext fun _ => propext (pools_iff nd ha hb sz)
      rw [eq]
      exact (after nd ha hb ba.symm hd cur (by omega)).2

#print axioms positive
#print axioms boundary_iff
#print axioms individual_iff
#print axioms pools_iff
#print axioms after
#print axioms ordinary_after
#print axioms every_good_count
#print axioms NeedsPool.optimal
#print axioms NeedsPool.no_open

end HHW.DistinguishedPair
