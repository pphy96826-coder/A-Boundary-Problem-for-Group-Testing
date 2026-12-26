import Lower.Count
import Lower.Reverse

/-!
A single tree serving all smaller inputs, up to Hamming distance one.
The auxiliary predicates here concern lists of labels, with
the usual identification of permutations at leaves of Lower.Tree.
-/

namespace HHW.Synchronization
open Lower

/-- Closed under adding more defective labels. -/
def Upward (P : List Nat → Prop) : Prop :=
  ∀ ⦃X Y : List Nat⦄, X ⊆ Y → P X → P Y

/-- No two members differ by the addition of one label. -/
def Separated (F : List Nat → Prop) : Prop :=
  ∀ ⦃X Y : List Nat⦄, F X → F Y → X ⊆ Y → X.length + 1 ≠ Y.length

def Layer (U : List Nat) (d : Nat) (P : List Nat → Prop) (X : List Nat) : Prop :=
  X.Nodup ∧ X ⊆ U ∧ X.length = d ∧ P X

def Selected (U : List Nat) (d : Nat) (P F : List Nat → Prop) (X : List Nat) : Prop :=
  X.Nodup ∧ X ⊆ U ∧ X.length ≤ d ∧ P X ∧ F X

def Parity (d : Nat) (X : List Nat) : Prop :=
  X.length % 2 = d % 2

theorem parity_separated (d : Nat) : Separated (Parity d) := by
  intro X Y fx fy _ eq
  unfold Parity at fx fy
  omega

variable {U X Y q : List Nat} {P F R : List Nat → Prop} {d h y : Nat}

/-- All feasible sizes up to the known upper limit. -/
def AtMost (U : List Nat) (d : Nat) (P : List Nat → Prop) (X : List Nat) : Prop :=
  X.Nodup ∧ X ⊆ U ∧ X.length ≤ d ∧ P X

/-- On lists with distinct entries, the corresponding two sets are
    identical or differ by one insertion or deletion. -/
def Near (X Y : List Nat) : Prop :=
  X.Perm Y ∨ (X ⊆ Y ∧ X.length+1 = Y.length) ∨ (Y ⊆ X ∧ Y.length+1 = X.length)

/-- A single OR tree whose leaves have Hamming diameter at most one.
    Neither a parity choice nor a separated subfamily is supplied. -/
inductive TreeUpToOne : Nat → (List Nat → Prop) → Prop where
  | leaf {h : Nat} {T : List Nat → Prop}
      (one : ∀ X Y, T X → T Y → Near X Y) : TreeUpToOne h T
  | ask {h : Nat} {T : List Nat → Prop} (q : List Nat)
      (no : TreeUpToOne h (fun X => T X ∧ ¬ Touch q X))
      (yes : TreeUpToOne h (fun X => T X ∧ Touch q X)) : TreeUpToOne (h+1) T

private theorem Near.length_bound (near : Near X Y) :
    X.length ≤ Y.length+1 ∧ Y.length ≤ X.length+1 := by
  rcases near with per | ⟨_,e⟩ | ⟨_,e⟩
  · have := per.length_eq
    omega
  · omega
  · omega

theorem Near.equal_length (near : Near X Y) (len : X.length = Y.length) :
    X.Perm Y := by
  rcases near with per | ⟨_,e⟩ | ⟨_,e⟩
  · exact per
  · omega
  · omega

/-- Three candidates reaching the same leaf include a repeated set. -/
theorem at_most_two {Z : List Nat} (xy : Near X Y) (yz : Near Y Z) (xz : Near X Z) :
    X.Perm Y ∨ Y.Perm Z ∨ X.Perm Z := by
  have := xy.length_bound
  have := yz.length_bound
  have := xz.length_bound
  by_cases a : X.length = Y.length
  · exact .inl (xy.equal_length a)
  by_cases b : Y.length = Z.length
  · exact .inr (.inl (yz.equal_length b))
  exact .inr (.inr (xz.equal_length (by omega)))

theorem TreeUpToOne.mono (t : TreeUpToOne h P) (sub : ∀ X, R X → P X) :
    TreeUpToOne h R := by
  induction t generalizing R with
  | leaf one => exact .leaf (fun X Y hx hy => one X Y (sub X hx) (sub Y hy))
  | ask q _ _ ih₀ ih₁ =>
    exact .ask q (ih₀ (fun X hx => ⟨sub X hx.1, hx.2⟩))
      (ih₁ (fun X hx => ⟨sub X hx.1, hx.2⟩))

private theorem TreeUpToOne.pad (t : TreeUpToOne h P) : TreeUpToOne (h+1) P :=
  .ask [] (t.mono (fun _ p => p.1)) (t.mono (fun _ p => p.1))

/-- The very same test tree resolves any separated restriction. -/
theorem TreeUpToOne.restrict (t : TreeUpToOne h P) (sep : Separated R)
    (sub : ∀ X, R X → P X) : Tree h R := by
  induction t generalizing R with
  | leaf one =>
    apply Tree.leaf
    intro X Y hx hy
    rcases one X Y (sub X hx) (sub Y hy) with per | ⟨s,e⟩ | ⟨s,e⟩
    · exact per
    · exact False.elim (sep hx hy s e)
    · exact False.elim (sep hy hx s e)
  | ask q _ _ ih₀ ih₁ =>
    apply Tree.ask q
    · exact ih₀ (fun _ _ a b => sep a.1 b.1) (fun X hx => ⟨sub X hx.1, hx.2⟩)
    · exact ih₁ (fun _ _ a b => sep a.1 b.1) (fun X hx => ⟨sub X hx.1, hx.2⟩)

private theorem selected_separated (sep : Separated F) : Separated (Selected U d P F) :=
  fun _ _ a b => sep a.2.2.2.2 b.2.2.2.2

private theorem selected_atMost (X : List Nat) (hx : Selected U d P F X) :
    AtMost U d P X := ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1⟩

private theorem extra (hu : U.Nodup) (lt : X.length < U.length) :
    ∃ x, x ∈ U ∧ x ∉ X := by
  apply Classical.byContradiction
  intro none
  have sub : U ⊆ X := by
    intro x hx
    apply Classical.byContradiction
    intro miss
    exact none ⟨x,hx,miss⟩
  exact Nat.not_le_of_gt lt (hu.length_le_of_subset sub)

private theorem extend_to (hu : U.Nodup) (lt : d < U.length)
    (nx : X.Nodup) (sx : X ⊆ U) (le : X.length ≤ d) :
    ∃ Y : List Nat, Y.Nodup ∧ Y ⊆ U ∧ Y.length = d ∧ X ⊆ Y := by
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction k generalizing X with
  | zero => exact ⟨X, nx, sx, by omega, List.Subset.refl _⟩
  | succ k ih =>
    obtain ⟨x,hx,miss⟩ := extra hu (X := X) (by omega)
    obtain ⟨Z, nz, sub, len, contains⟩ :=
      ih (List.nodup_cons.mpr ⟨miss,nx⟩)
        (List.cons_subset.mpr ⟨hx,sx⟩) (by rw [List.length_cons]; omega)
    exact ⟨Z, nz, sub, len, (List.cons_subset.mp contains).2⟩

/-- With a spare good item, an exact-layer leaf cannot also contain
    a strictly smaller input satisfying the upward constraints. -/
private theorem leaf_exact (hu : U.Nodup) (lt : d < U.length) (up : Upward P)
    (one : ∀ X Y, Layer U d P X → Layer U d P Y → X.Perm Y)
    (sel : AtMost U d P X) : Layer U d P X := by
  obtain ⟨nx, sx, len, px⟩ := sel
  refine ⟨nx, sx, ?_, px⟩
  apply Nat.le_antisymm len
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨Z,nz,sz,ez,xz⟩ := extend_to hu lt nx sx len
  obtain ⟨y,yu,yz⟩ := extra hu (X := Z) (by omega)
  obtain ⟨x,xz',miss⟩ := extra nz (X := X) (by omega)
  have sub : X ⊆ Z.erase x := by
    intro i hi
    exact nz.mem_erase_iff.mpr ⟨fun e => miss (e ▸ hi), xz hi⟩
  have other : Layer U d P (y :: Z.erase x) :=
    ⟨List.nodup_cons.mpr ⟨fun m => yz (List.mem_of_mem_erase m), nz.erase x⟩,
      List.cons_subset.mpr ⟨yu, List.erase_subset.trans sz⟩,
      by rw [List.length_cons, List.length_erase_of_mem xz']; omega,
      up (List.subset_cons_of_subset _ sub) px⟩
  have per := one Z _ ⟨nz, sz, ez, up xz px⟩ other
  exact yz (per.mem_iff.mpr List.mem_cons_self)

private def Varies (P : List Nat → Prop) (x : Nat) : Prop :=
  ∃ X Y, P X ∧ P Y ∧ x ∈ X ∧ x ∉ Y

/-- If at most one coordinate varies, any two candidates are near. -/
private theorem variable_leaf (nd : ∀ X, P X → X.Nodup)
    (one : ∀ a b, Varies P a → Varies P b → a = b)
    (px : P X) (py : P Y) : Near X Y := by
  have diff (S T : List Nat) (ps : P S) (pt : P T) (bad : ¬ S ⊆ T) :
      T ⊆ S ∧ T.length+1 = S.length := by
    have find : ∃ a, a ∈ S ∧ a ∉ T := by
      apply Classical.byContradiction
      intro none
      exact bad (fun a ha => Classical.byContradiction fun m => none ⟨a,ha,m⟩)
    obtain ⟨a,ha,miss⟩ := find
    have va : Varies P a := ⟨S,T,ps,pt,ha,miss⟩
    have st : T ⊆ S := by
      intro i hi
      apply Classical.byContradiction
      intro m
      have e := one a i va ⟨T,S,pt,ps,hi,m⟩
      exact miss (e ▸ hi)
    have ts : S ⊆ a :: T := by
      intro i hi
      by_cases hit : i ∈ T
      · exact List.mem_cons.mpr (.inr hit)
      · exact List.mem_cons.mpr (.inl (one i a ⟨S,T,ps,pt,hi,hit⟩ va))
    have lo := (List.nodup_cons.mpr ⟨miss, nd _ pt⟩).length_le_of_subset
      (List.cons_subset.mpr ⟨ha, st⟩)
    have high := (nd _ ps).length_le_of_subset ts
    rw [List.length_cons] at lo high
    exact ⟨st,by omega⟩
  by_cases st : X ⊆ Y
  · by_cases ts : Y ⊆ X
    · exact .inl ((List.perm_ext_iff_of_nodup (nd _ px) (nd _ py)).mpr
        (fun _ => ⟨fun hi => st hi,fun hi => ts hi⟩))
    · exact .inr (.inl (diff Y X py px ts))
  · exact .inr (.inr (diff X Y px py st))

/-- The comparison family places a defective at y and omits x from U.
    A test either has a constant answer or isolates one omitted label.
    In the latter case test that label, and reuse the positive continuation
    on *both* branches because the tested label no longer varies. -/
private theorem sibling_transfer (hu : U.Nodup) (out : y ∉ U) (t : Tree h R)
    (nd : ∀ X, P X → X.Nodup)
    (embed : ∀ x, Varies P x → x ∈ U ∧ R (y :: U.erase x)) : TreeUpToOne h P := by
  induction t generalizing P with
  | leaf one =>
    refine TreeUpToOne.leaf (fun X Y px py => variable_leaf nd ?_ px py)
    intro a b va vb
    obtain ⟨ua,ra⟩ := embed a va
    obtain ⟨ub,rb⟩ := embed b vb
    apply Classical.byContradiction
    intro ne
    have ma : a ∈ y :: U.erase b :=
      .tail _ (hu.mem_erase_iff.mpr ⟨ne, ua⟩)
    rcases List.mem_cons.mp ((one _ _ ra rb).mem_iff.mpr ma) with ay | em
    · exact out (ay ▸ ua)
    · exact (hu.mem_erase_iff.mp em).1 rfl
  | @ask h R q _ _ no yes =>
    by_cases act : ∃ a, Varies P a ∧ a ∈ q
    · obtain ⟨a,va,qa⟩ := act
      have ua := (embed a va).1
      have pos (x : Nat) (vx : Varies P x) (ne : a ≠ x) :
          x ∈ U ∧ R (y :: U.erase x) ∧ Touch q (y :: U.erase x) :=
        ⟨(embed x vx).1, (embed x vx).2,
          a, List.Mem.tail _ (hu.mem_erase_iff.mpr ⟨ne,ua⟩), qa⟩
      refine TreeUpToOne.ask [a] ?_ ?_
      · apply yes (fun _ st => nd _ st.1)
        rintro x ⟨S,T,⟨ps,miss⟩,⟨pt,_⟩,xs,xt⟩
        apply pos x ⟨S,T,ps,pt,xs,xt⟩
        rintro rfl
        exact miss ⟨_,xs,List.mem_cons_self⟩
      · apply yes (fun _ st => nd _ st.1)
        rintro x ⟨S,T,⟨ps,_⟩,⟨pt,touch⟩,xs,xt⟩
        apply pos x ⟨S,T,ps,pt,xs,xt⟩
        rintro rfl
        obtain ⟨i, hi, iq⟩ := touch
        exact xt ((List.mem_singleton.mp iq) ▸ hi)
    · by_cases hit : Touch q (y :: U)
      · have child : TreeUpToOne h P := by
          apply yes nd
          intro x vx
          obtain ⟨ux,rx⟩ := embed x vx
          refine ⟨ux,rx,?_⟩
          obtain ⟨i, hi, iq⟩ := hit
          refine ⟨i,?_,iq⟩
          rcases List.mem_cons.mp hi with rfl | iu
          · exact List.mem_cons_self
          · exact .tail _ (hu.mem_erase_iff.mpr
              ⟨fun e => act ⟨x,vx,e ▸ iq⟩,iu⟩)
        exact child.pad
      · have child : TreeUpToOne h P := by
          apply no nd
          intro x vx
          obtain ⟨ux,rx⟩ := embed x vx
          refine ⟨ux,rx,?_⟩
          rintro ⟨i,hi,iq⟩
          exact hit ⟨i,List.mem_cons.mpr ((List.mem_cons.mp hi).imp_right
            List.mem_of_mem_erase),iq⟩
        exact child.pad

private theorem sub_avoid (sx : X ⊆ U) (miss : ¬ Touch q X) :
    X ⊆ avoid U q := by
  intro i hi
  exact List.mem_filter.mpr ⟨sx hi, decide_eq_true (fun iq => miss ⟨i,hi,iq⟩)⟩

private theorem lift_negative (hu : U.Nodup) (lt : d < U.length)
    (up : Upward P)
    (agree : (avoid U q).length = d)
    (yes : Tree h (fun X => Layer U d P X ∧ Touch q X)) :
    TreeUpToOne h (fun X => AtMost U d P X ∧ ¬ Touch q X) := by
  let V := avoid U q
  have nv : V.Nodup := List.Pairwise.filter _ hu
  have len : V.length = d := agree
  obtain ⟨y, yu, yv⟩ := extra hu (X := V) (by omega)
  have yq : y ∈ q := by
    apply Classical.byContradiction
    intro miss
    exact yv (List.mem_filter.mpr ⟨yu,decide_eq_true miss⟩)
  apply sibling_transfer nv yv yes (fun _ hx => hx.1.1)
  rintro x ⟨X,Y,⟨sx,mx⟩,⟨sy,my⟩,ix,iy⟩
  have xv : x ∈ V := sub_avoid sx.2.1 mx ix
  have sub : Y ⊆ V.erase x := by
    intro i hi
    exact nv.mem_erase_iff.mpr ⟨fun eq => iy (eq ▸ hi),sub_avoid sy.2.1 my hi⟩
  refine ⟨xv,⟨List.nodup_cons.mpr ⟨fun m => yv (List.mem_of_mem_erase m), nv.erase x⟩,
    List.cons_subset.mpr ⟨yu,?_⟩, ?_, up (List.subset_cons_of_subset y sub) sy.2.2.2⟩,
    y, List.mem_cons_self, yq⟩
  · intro i hi
    exact (List.mem_filter.mp (List.mem_of_mem_erase hi)).1
  · rw [List.length_cons,List.length_erase_of_mem xv]
    have := List.length_pos_of_mem xv
    omega

/-- The branch predicate for the lifted problem retains the exact
    first query q. Forced answers are harmless in the list model. -/
def Both (h : Nat) (q : List Nat) (T : List Nat → Prop) : Prop :=
  Tree h (fun X => T X ∧ ¬ Touch q X) ∧ Tree h (fun X => T X ∧ Touch q X)

def BothUpToOne (h : Nat) (q : List Nat) (T : List Nat → Prop) : Prop :=
  TreeUpToOne h (fun X => T X ∧ ¬ Touch q X) ∧ TreeUpToOne h (fun X => T X ∧ Touch q X)

private theorem branches
    (ih : ∀ {V G}, V.Nodup → d < V.length → Upward G →
      Tree h (Layer V d G) → TreeUpToOne h (AtMost V d G))
    (hu : U.Nodup) (lt : d < U.length) (up : Upward P)
    (room : d ≤ (avoid U q).length) (both : Both h q (Layer U d P)) :
    BothUpToOne h q (AtMost U d P) := by
  constructor
  · by_cases eq : (avoid U q).length = d
    · exact lift_negative hu lt up eq both.2
    have no : Tree h (Layer (avoid U q) d P) := by
      apply both.1.mono
      rintro X ⟨nd, sx, len, px⟩
      refine ⟨⟨nd,fun _ m => (List.mem_filter.mp (sx m)).1,len,px⟩,?_⟩
      rintro ⟨i,hi,iq⟩
      exact of_decide_eq_true (List.mem_filter.mp (sx hi)).2 iq
    apply (ih (V := avoid U q) (List.Pairwise.filter _ hu) (by omega) up no).mono
    rintro X ⟨⟨nd, sx, rest⟩,miss⟩
    exact ⟨nd,sub_avoid sx miss,rest⟩
  · let G := fun X => P X ∧ Touch q X
    have ug : Upward G := by
      intro X Y sub
      rintro ⟨px,i,hi,hq⟩
      exact ⟨up sub px,i,sub hi,hq⟩
    have yes : Tree h (Layer U d G) := by
      apply both.2.mono
      rintro X ⟨nd,sx,len,px,y⟩
      exact ⟨⟨nd,sx,len,px⟩,y⟩
    apply (ih hu lt ug yes).mono
    rintro X ⟨⟨nd,sx,len,px⟩,y⟩
    exact ⟨nd,sx,len,⟨px,y⟩⟩

/-- Universal synchronization. A single tree at the exact-layer budget
    distinguishes every pair at Hamming distance at least two among all
    feasible inputs of size at most d. -/
theorem common_tree (hu : U.Nodup) (lt : d < U.length)
    (up : Upward P) (sol : Tree h (Layer U d P)) :
    TreeUpToOne h (AtMost U d P) := by
  induction h generalizing U P with
  | zero =>
    cases sol with
    | leaf one =>
      exact TreeUpToOne.leaf (fun _ _ sx sy =>
        Or.inl (one _ _ (leaf_exact hu lt up one sx) (leaf_exact hu lt up one sy)))
  | succ h ih =>
    cases sol with
    | leaf one =>
      exact TreeUpToOne.leaf (fun _ _ sx sy =>
        Or.inl (one _ _ (leaf_exact hu lt up one sx) (leaf_exact hu lt up one sy)))
    | ask q no yes =>
      by_cases room : d ≤ (avoid U q).length
      · obtain ⟨n,p⟩ := branches ih hu lt up room ⟨no,yes⟩
        exact .ask q n p
      · have t : Tree h (Layer U d P) := by
          apply yes.mono
          intro X hx
          refine ⟨hx,?_⟩
          apply Classical.byContradiction
          intro miss
          have le := hx.1.length_le_of_subset (sub_avoid hx.2.1 miss)
          exact room (hx.2.2.1 ▸ le)
        have child := ih hu lt up t
        exact child.pad

/-- Preserve any first query for which a negative answer is possible.
    In particular every informative first query can be retained. -/
theorem common_first (hu : U.Nodup) (lt : d < U.length)
    (up : Upward P)
    (hasNo : ∃ X, Layer U d P X ∧ ¬ Touch q X)
    (both : Both h q (Layer U d P)) :
    BothUpToOne h q (AtMost U d P) := by
  obtain ⟨X,hx,miss⟩ := hasNo
  have le := hx.1.length_le_of_subset (sub_avoid hx.2.1 miss)
  have room : d ≤ (avoid U q).length := hx.2.2.1 ▸ le
  exact branches (fun v l g => common_tree v l g) hu lt up room both

/-- Restriction to the exact layer supplies the converse. -/
theorem common_iff (hu : U.Nodup) (lt : d < U.length) (up : Upward P) :
    Tree h (Layer U d P) ↔ TreeUpToOne h (AtMost U d P) := by
  refine ⟨common_tree hu lt up, fun t => t.restrict ?_ ?_⟩
  · intro X Y hx hy _
    have := hx.2.2.1
    have := hy.2.2.1
    omega
  · exact fun _ hx => ⟨hx.1,hx.2.1,Nat.le_of_eq hx.2.2.1,hx.2.2.2⟩

/-- Any tree for the exact layer of an upward family gives a tree of
    the same height for any separated subfamily at sizes at most d. -/
theorem synchronize (hu : U.Nodup) (lt : d < U.length)
    (up : Upward P) (sep : Separated F) (sol : Tree h (Layer U d P)) :
    Tree h (Selected U d P F) :=
  (common_tree hu lt up sol).restrict (selected_separated sep) selected_atMost

theorem synchronize_first (hu : U.Nodup) (lt : d < U.length)
    (up : Upward P) (sep : Separated F)
    (hasNo : ∃ X, Layer U d P X ∧ ¬ Touch q X)
    (both : Both h q (Layer U d P)) :
    Both h q (Selected U d P F) := by
  obtain ⟨no, yes⟩ := common_first hu lt up hasNo both
  have separated : Separated (Selected U d P F) := selected_separated sep
  constructor
  · exact no.restrict (fun _ _ a b => separated a.1 b.1)
      (fun X hx => ⟨selected_atMost X hx.1, hx.2⟩)
  · exact yes.restrict (fun _ _ a b => separated a.1 b.1)
      (fun X hx => ⟨selected_atMost X hx.1, hx.2⟩)

#print axioms at_most_two
#print axioms common_iff
#print axioms common_first

/-- Standard side information from previous positive tests. -/
def Meets (pools : List (List Nat)) (X : List Nat) : Prop :=
  ∀ p ∈ pools, Touch p X

theorem upward_meets (pools : List (List Nat)) : Upward (Meets pools) := by
  intro X Y sub m p hp
  obtain ⟨a, ax, aq⟩ := m p hp
  exact ⟨a,sub ax,aq⟩

variable {pools : List (List Nat)}

def Synchronized (U : List Nat) (d : Nat) (pools : List (List Nat)) :=
  Selected U d (Meets pools) (Parity d)

/-- Exact and synchronized instances are solvable at precisely the same
    budgets, including for nonempty lists of previous positive pools. -/
theorem parity_iff (hu : U.Nodup) (lt : d < U.length) :
    Solve h U d pools ↔ Tree h (Synchronized U d pools) := by
  constructor
  · exact synchronize hu lt (upward_meets pools) (parity_separated d)
  · intro t
    apply t.mono
    rintro X ⟨nd,sx,eq,m⟩
    exact ⟨nd,sx,Nat.le_of_eq eq,m,by simp [Parity,eq]⟩

theorem parity_first (hu : U.Nodup) (lt : d < U.length)
    (hasNo : ∃ X, Valid U d pools X ∧ ¬ Touch q X)
    (both : Both h q (Valid U d pools)) :
    Both h q (Synchronized U d pools) :=
  synchronize_first hu lt (upward_meets pools) (parity_separated d) hasNo both

#print axioms synchronize
#print axioms synchronize_first
#print axioms parity_iff
#print axioms parity_first

/-- One singleton test per unresolved leaf suffices when the caller
    needs to identify every input and has no parity information. -/
theorem TreeUpToOne.resolve (t : TreeUpToOne h P) (nd : ∀ X, P X → X.Nodup) :
    Tree (h+1) P := by
  induction t with
  | @leaf h P one =>
    by_cases varies : ∃ a, Varies P a
    · obtain ⟨a,S,T,ps,pt,sa,ta⟩ := varies
      refine Tree.ask [a] (Tree.leaf ?_) (Tree.leaf ?_)
      · rintro X Y ⟨px,mx⟩ ⟨py,my⟩
        rcases at_most_two (one X Y px py) (one Y S py ps) (one X S px ps) with eq | eq | eq
        · exact eq
        · exact False.elim (my ⟨a,eq.mem_iff.mpr sa,List.mem_cons_self⟩)
        · exact False.elim (mx ⟨a,eq.mem_iff.mpr sa,List.mem_cons_self⟩)
      · rintro X Y ⟨px,i,ix,iq⟩ ⟨py,j,jy,jq⟩
        rcases at_most_two (one X Y px py) (one Y T py pt) (one X T px pt) with eq | eq | eq
        · exact eq
        · exact False.elim (ta (eq.mem_iff.mp ((List.mem_singleton.mp jq) ▸ jy)))
        · exact False.elim (ta (eq.mem_iff.mp ((List.mem_singleton.mp iq) ▸ ix)))
    · apply Tree.leaf
      intro X Y px py
      apply (List.perm_ext_iff_of_nodup (nd X px) (nd Y py)).mpr
      intro i
      exact ⟨fun ix => Classical.byContradiction fun miss =>
          varies ⟨i,X,Y,px,py,ix,miss⟩,
        fun iy => Classical.byContradiction fun miss =>
          varies ⟨i,Y,X,py,px,iy,miss⟩⟩
  | ask q _ _ no yes =>
    exact .ask q (no (fun _ hx => nd _ hx.1)) (yes (fun _ hx => nd _ hx.1))

/-- Compare the original mask model with the relaxed task on all
    supports of size at most d. -/
theorem solvable_iff_common {n : Nat} (lt : d < n) :
    Solvable n d h ↔ TreeUpToOne h (AtMost (List.range n) d (Meets [])) :=
  solvable_iff_solve.trans
    (common_iff List.nodup_range (by simpa using lt : d < (List.range n).length)
      (upward_meets []))

/-- With an upper bound in place of the exact count, the minimax
    height lies between the exact-layer height and that height plus one.
    The same statement holds in the presence of positive constraints. -/
theorem one_more (hu : U.Nodup) (lt : d < U.length) (up : Upward P) :
    (Tree h (AtMost U d P) → Tree h (Layer U d P)) ∧
    (Tree h (Layer U d P) → Tree (h+1) (AtMost U d P)) :=
  ⟨fun t => t.mono (fun _ hx =>
    ⟨hx.1,hx.2.1,Nat.le_of_eq hx.2.2.1,hx.2.2.2⟩),
   fun t => (common_tree hu lt up t).resolve (fun _ hx => hx.1)⟩

#print axioms solvable_iff_common
#print axioms one_more

/- Cardinal consequences. A list D of distinct sizes makes the
   additivity over different layers explicit. -/

def total (U D : List Nat) (pools : List (List Nat)) : Nat :=
  (D.map (fun k => count U k pools)).sum

private theorem total_split (U D : List Nat) (pools : List (List Nat)) (q : List Nat) :
    total U D pools = total (avoid U q) D pools + total U D (q :: pools) := by
  induction D with
  | nil => rfl
  | cons k D ih =>
    unfold total at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [count_split U k pools q, ih]
    omega

variable {D : List Nat}

private theorem total_pos (hu : U.Nodup) (pos : 0 < total U D pools) :
    ∃ k ∈ D, ∃ X, Valid U k pools X := by
  induction D with
  | nil => exact False.elim ((Nat.lt_irrefl 0) pos)
  | cons k D ih =>
    change 0 < count U k pools + total U D pools at pos
    by_cases pk : 0 < count U k pools
    · exact ⟨k, List.mem_cons_self, count_pos hu pk⟩
    · obtain ⟨j,hj,ex⟩ := ih (by omega)
      exact ⟨j,List.Mem.tail _ hj,ex⟩

private theorem total_leaf (hu : U.Nodup) (nd : D.Nodup)
    (covers : ∀ k ∈ D, ∀ X, Valid U k pools X → P X)
    (one : ∀ X Y, P X → P Y → X.Perm Y) : total U D pools ≤ 1 := by
  induction D with
  | nil => exact Nat.zero_le _
  | cons k D ih =>
    obtain ⟨miss, nd⟩ := List.nodup_cons.mp nd
    have small := ih nd (fun j hj => covers j (.tail _ hj))
    have cap := count_one (U := U) (d := k) (R := pools) hu (fun X Y hx hy =>
      one X Y (covers k (.head _) X hx) (covers k (.head _) Y hy))
    change count U k pools + total U D pools ≤ 1
    by_cases pk : 0 < count U k pools
    · by_cases pd : 0 < total U D pools
      · obtain ⟨X,hx⟩ := count_pos hu pk
        obtain ⟨j,hj,Y,hy⟩ := total_pos hu pd
        have eq := (one X Y (covers k (.head _) X hx)
          (covers j (.tail _ hj) Y hy)).length_eq
        rw [hx.2.2.1,hy.2.2.1] at eq
        exact False.elim (miss (eq ▸ hj))
      · omega
    · omega

/-- Leaf capacity applied to an arbitrary list of distinct sizes. -/
theorem total_le (hu : U.Nodup) (nd : D.Nodup)
    (t : Tree h P) (covers : ∀ k ∈ D, ∀ X, Valid U k pools X → P X) :
    total U D pools ≤ 2^h := by
  induction t generalizing U pools with
  | leaf one => exact Nat.le_trans (total_leaf hu nd covers one) (Nat.two_pow_pos _)
  | @ask h P q _ _ ih₀ ih₁ =>
    rw [total_split U D pools q, Nat.pow_succ, Nat.mul_two]
    apply Nat.add_le_add
    · apply ih₀ (List.Pairwise.filter _ hu)
      intro k hk X hx
      refine ⟨covers k hk X ⟨hx.1,fun _ m => (List.mem_filter.mp (hx.2.1 m)).1,hx.2.2⟩,?_⟩
      rintro ⟨a,ha,hq⟩
      exact of_decide_eq_true (List.mem_filter.mp (hx.2.1 ha)).2 hq
    · apply ih₁ hu
      intro k hk X hx
      exact ⟨covers k hk X ⟨hx.1,hx.2.1,hx.2.2.1,fun _ m => hx.2.2.2 _ (.tail _ m)⟩,
        hx.2.2.2 q (.head _)⟩

/-- More generally one may choose any nonconsecutive sizes in [0,d]. -/
theorem separated_count_le (hu : U.Nodup) (lt : d < U.length)
    (t : Solve h U d pools) (nd : D.Nodup) (le : ∀ k ∈ D, k ≤ d)
    (gap : ∀ k ∈ D, k+1 ∉ D) : total U D pools ≤ 2^h := by
  let F := fun X : List Nat => X.length ∈ D
  have sep : Separated F := by
    intro X Y fx fy _ e
    exact gap X.length fx (e ▸ fy)
  have tree := synchronize hu lt (upward_meets pools) sep t
  apply total_le hu nd tree
  intro k hk X hx
  exact ⟨hx.1,hx.2.1,by rw [hx.2.2.1]; exact le k hk,hx.2.2.2,by
    change X.length ∈ D
    rwa [hx.2.2.1]⟩

/-- All nonnegative k ≤ d congruent to d modulo two. -/
def levels (d : Nat) : List Nat :=
  (List.range (d+1)).filter (fun k => k%2 == d%2)

theorem mem_levels {k : Nat} : k ∈ levels d ↔ k ≤ d ∧ k%2 = d%2 := by
  simp only [levels,List.mem_filter,List.mem_range,beq_iff_eq,Nat.lt_succ_iff]

theorem parity_count_le (hu : U.Nodup) (lt : d < U.length) (t : Solve h U d pools) :
    total U (levels d) pools ≤ 2^h := by
  apply separated_count_le hu lt t (List.Pairwise.filter _ List.nodup_range)
    (fun _ hk => (mem_levels.mp hk).1)
  intro k hk hk'
  have := (mem_levels.mp hk).2
  have := (mem_levels.mp hk').2
  omega

/-- For an informative first test, both child capacities apply to the
    joint parity family. The negative child may have just d labels left. -/
theorem parity_first_counts (hu : U.Nodup) (lt : d < U.length)
    (hasNo : ∃ X, Valid U d pools X ∧ ¬ Touch q X)
    (both : Both h q (Valid U d pools)) :
    total (avoid U q) (levels d) pools ≤ 2^h ∧ total U (levels d) (q :: pools) ≤ 2^h := by
  obtain ⟨n,p⟩ := parity_first hu lt hasNo both
  have nd : (levels d).Nodup := List.Pairwise.filter _ List.nodup_range
  constructor
  · apply total_le (List.Pairwise.filter _ hu) nd n
    intro k hk X hx
    obtain ⟨le,par⟩ := mem_levels.mp hk
    rw [← hx.2.2.1] at le par
    refine ⟨⟨hx.1,fun _ m => (List.mem_filter.mp (hx.2.1 m)).1,le,hx.2.2.2,par⟩,?_⟩
    rintro ⟨a,ha,hq⟩
    exact of_decide_eq_true (List.mem_filter.mp (hx.2.1 ha)).2 hq
  · apply total_le hu nd p
    intro k hk X hx
    obtain ⟨le,par⟩ := mem_levels.mp hk
    rw [← hx.2.2.1] at le par
    exact ⟨⟨hx.1,hx.2.1,le,fun _ m => hx.2.2.2 _ (.tail _ m),par⟩,hx.2.2.2 q (.head _)⟩

#print axioms parity_first_counts

/-- Unrestricted inputs in the original mask model, with the right
    hand side bounding the sum of binomial coefficients at all the
    parity-compatible levels from d down to zero or one. -/
theorem binomial_sum_le {n : Nat} (lt : d < n) (sol : Solvable n d h) :
    ((levels d).map (binom n)).sum ≤ 2^h := by
  have bound := parity_count_le List.nodup_range (by simpa using lt : d < (List.range n).length)
    (ofSolvable sol)
  have eq (k : Nat) : count (List.range n) k [] = binom n k := by
    change binom (List.range n).length k = binom n k
    rw [List.length_range]
  simpa only [total, eq] using bound

#print axioms total_le
#print axioms separated_count_le
#print axioms parity_count_le
#print axioms binomial_sum_le

end HHW.Synchronization
