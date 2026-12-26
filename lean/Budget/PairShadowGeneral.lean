import Budget.PairShadowPath
import Budget.EqualTools

/-!
# An additive bound for higher upper shadows

A base family F consists of s-element subsets of U. Inputs include
A ++ Y for every A in F and every k-set Y outside A satisfying the
external positive constraints R. No constraint in R may meet any A.

Separating these unions costs at least the depth of the problem on Y
plus the minimum number of positive labels isolating any member of F.
The projected problem on Y must have at least two candidates. The
case k = 0 is also included when R is empty.

Queries may have arbitrary lengths. The projected tree obeys the
original pathwise large-query budget.
-/

namespace HHW.Budget.Shadow

open Lower (Touch Valid avoid)
open ExactPairs.Shadow (Isolates)

variable {s k b c h j i v : Nat}
  {U V X Y A B K q : List Nat} {R : List (List Nat)}
  {F P : List Nat → Prop}

/-- The bases are s-sets, all disjoint from the external constraints. -/
def Uniform (U : List Nat) (s : Nat) (R : List (List Nat)) (F : List Nat → Prop) : Prop :=
  ∀ A, F A → A.Nodup ∧ A ⊆ U ∧ A.length = s ∧ ∀ p ∈ R, ¬ Touch p A

/-- Every required input belongs to the predicate solved by the tree. -/
def Expands (U : List Nat) (k : Nat) (R : List (List Nat))
    (F P : List Nat → Prop) : Prop :=
  ∀ A Y, F A → Valid (avoid U A) k R Y → P (A ++ Y)

private theorem mem_diff : i ∈ avoid U A ↔ i ∈ U ∧ i ∉ A := by
  simp [avoid]

private theorem append_cancel (ep : (A ++ X).Perm (A ++ Y)) : X.Perm Y := by
  induction A with
  | nil => simpa only [List.nil_append] using ep
  | cons _ _ ih => exact ih ep.cons_inv

private theorem mark (iso : Isolates (fun X => F X ∧ v ∈ X) j h) :
    Isolates F j (h+1) := by
  obtain ⟨K,X,⟨f,m⟩,sub,l,u⟩ := iso
  refine ⟨v::K,X,f,List.cons_subset.mpr ⟨m,sub⟩,by rw [List.length_cons]; omega,?_⟩
  intro Y hy ky
  obtain ⟨vy,rest⟩ := List.cons_subset.mp ky
  exact u _ ⟨hy,vy⟩ rest

private theorem lift (iso : Isolates F j h) (le : i ≤ j+1) :
    Isolates F i (h+1) := by
  obtain ⟨K,A,f,sub,size,forced⟩ := iso
  exact ⟨K,A,f,sub,by omega,forced⟩

/-- Changing the chosen base preserves the projected problem. Labels
    used in the external constraints are fixed. The remaining labels
    are matched in order of occurrence in their two free lists. -/
private theorem change_base (nd : U.Nodup) (well : Uniform U s R F) (fa : F A) (fb : F B)
    (t : Solve b h (avoid U B) k R) : Solve b h (avoid U A) k R := by
  let C := avoid U R.flatten
  let L := avoid C A
  let M := avoid C B
  have nc : C.Nodup := nd.sublist (List.filter_sublist ..)
  have nm : M.Nodup := nc.sublist (List.filter_sublist ..)
  have disjoint (X) (fx : F X) (x) (m : x ∈ X) : x ∉ R.flatten := by
    intro z
    obtain ⟨p,hp,xp⟩ := List.mem_flatten.mp z
    exact (well X fx).2.2.2 p hp ⟨x,m,xp⟩
  have sub (X) (fx : F X) : X ⊆ C :=
    fun x hx => mem_diff.mpr ⟨(well X fx).2.1 hx,disjoint _ fx _ hx⟩
  have size : L.length = M.length := by
    have la := Equal.avoid_len nc (well A fa).1 (sub _ fa)
    have lb := Equal.avoid_len nc (well B fb).1 (sub _ fb)
    rw [(well A fa).2.2.1] at la
    rw [(well B fb).2.2.1] at lb
    unfold L M
    omega
  let f (x : Nat) := if x ∈ R.flatten then x else M[L.idxOf x]?.getD 0
  let g (y : Nat) := if y ∈ R.flatten then y else L[M.idxOf y]?.getD 0
  have maps (x) (hx : x ∈ avoid U A) : g (f x) = x ∧ f x ∈ avoid U B := by
    obtain ⟨xu,xa⟩ := mem_diff.mp hx
    by_cases xr : x ∈ R.flatten
    · simp only [g,f,if_pos xr]
      exact ⟨True.intro,mem_diff.mpr ⟨xu,fun xb => disjoint _ fb _ xb xr⟩⟩
    have xl : x ∈ L := mem_diff.mpr ⟨mem_diff.mpr ⟨xu,xr⟩,xa⟩
    have ltL := List.idxOf_lt_length_iff.mpr xl
    have ltM : L.idxOf x < M.length := size ▸ ltL
    have inside := mem_diff.mp (show M[L.idxOf x] ∈ M from List.getElem_mem ltM)
    have free := mem_diff.mp inside.1
    have eq : f x = M[L.idxOf x] := by
      unfold f
      rw [if_neg xr,List.getElem?_eq_getElem ltM]
      rfl
    rw [eq]
    refine ⟨?_,mem_diff.mpr ⟨free.1,inside.2⟩⟩
    simp only [g,if_neg free.2,nm.idxOf_getElem _ ltM,List.getElem?_eq_getElem ltL]
    exact List.getElem_idxOf ltL
  apply Equal.relabel (V := avoid U A) f g (fun x hx => (maps x hx).1) t
  intro X val
  refine ⟨val.2.1,?_,?_,by simp [val.2.2.1],?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ val.1
    intro x y xm ym ne eq
    have e := congrArg g eq
    rw [(maps _ (val.2.1 xm)).1,(maps _ (val.2.1 ym)).1] at e
    exact ne e
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (maps x (val.2.1 hx)).2
  · intro p hp
    obtain ⟨x,xm,xp⟩ := val.2.2.2 p hp
    have xr := List.mem_flatten.mpr ⟨_,hp,xp⟩
    exact ⟨x,List.mem_map.mpr ⟨x,xm,by unfold f; rw [if_pos xr]⟩,xp⟩

/-- Once a fixed extra set works for all bases, follow positive
    answers whenever a base label can be marked. -/
private theorem fixed (t : Tree b h P) (live : ∃ A, F A)
    (common : ∀ A, F A → ¬ Touch Y A ∧ P (A ++ Y)) : Isolates F 0 h := by
  induction t generalizing F with
  | leaf one =>
    obtain ⟨A,fa⟩ := live
    refine ⟨[],A,fa,by simp,by simp,?_⟩
    intro B fb _ i ia
    have m := (one _ _ (common _ fa).2 (common _ fb).2).subset
      (List.mem_append.mpr (.inl ia))
    exact (List.mem_append.mp m).resolve_right (fun iy => (common _ fa).1 ⟨i,ia,iy⟩)
  | ask q _ _ _ _ no yes =>
    by_cases met : ∃ v ∈ q, ∃ A, F A ∧ v ∈ A
    · obtain ⟨v,vq,A,fa,va⟩ := met
      apply mark (v := v)
      apply yes ⟨A,fa,va⟩
      intro B fb
      exact ⟨(common _ fb.1).1,(common _ fb.1).2,v,List.mem_append.mpr (.inl fb.2),vq⟩
    by_cases hit : Touch q Y
    · refine lift (yes live ?_) (by omega)
      intro A fa
      obtain ⟨i,iy,iq⟩ := hit
      exact ⟨(common _ fa).1,(common _ fa).2,i,List.mem_append.mpr (.inr iy),iq⟩
    · refine lift (no live ?_) (by omega)
      intro A fa
      refine ⟨(common _ fa).1,(common _ fa).2,?_⟩
      rintro ⟨i,im,iq⟩
      exact (List.mem_append.mp im).elim (fun m => met ⟨i,iq,A,fa,m⟩)
        (fun m => hit ⟨i,m,iq⟩)

private theorem avoid_iff :
    Valid (avoid (avoid U q) A) k R X ↔ Valid (avoid U A) k R X ∧ ¬ Touch q X := by
  constructor
  · intro val
    have sub (i) (ix : i ∈ X) := mem_diff.mp (val.2.1 ix)
    refine ⟨⟨val.1,fun i ix => mem_diff.mpr
      ⟨(mem_diff.mp (sub i ix).1).1,(sub i ix).2⟩,val.2.2⟩,?_⟩
    rintro ⟨i,ix,iq⟩
    exact (mem_diff.mp (sub i ix).1).2 iq
  · rintro ⟨val,miss⟩
    refine ⟨val.1,?_,val.2.2⟩
    intro i ix
    obtain ⟨iu,ia⟩ := mem_diff.mp (val.2.1 ix)
    exact mem_diff.mpr ⟨mem_diff.mpr ⟨iu,fun iq => miss ⟨i,ix,iq⟩⟩,ia⟩

private theorem zero_unique (sol : Solve b 0 U k R) :
    ∀ X Y, Valid U k R X → Valid U k R Y → X.Perm Y := by
  cases sol with
  | leaf one => exact one

/-- If the positive projection has a single candidate and the
    unsplit projection does not, this candidate cannot contain any
    base label. Otherwise a base label could be exchanged for a new
    label in another candidate without destroying any positive hit. -/
private theorem common_positive (well : Uniform U s (q::R) F)
    (hard : ¬ Solve b 0 (avoid U A) k R)
    (one : Solve c 0 (avoid U A) k (q::R))
    (val : Valid (avoid U A) k (q::R) Y) :
    ∀ B, F B → Valid (avoid U B) k (q::R) Y := by
  intro B fb
  refine ⟨val.1,?_,val.2.2⟩
  intro v vy
  refine mem_diff.mpr ⟨(mem_diff.mp (val.2.1 vy)).1,?_⟩
  intro vb
  apply hard
  have free (p) (hp : p ∈ q::R) : v ∉ p :=
    fun vp => (well _ fb).2.2.2 _ hp ⟨v,vb,vp⟩
  have closed := Lower.Pair.valid_closed (U := avoid U A) (d := k)
    (b := v) (R := R) (fun p hp => free p (.tail _ hp))
  have all (Z) (vz : Valid (avoid U A) k R Z) : v ∈ Z := by
    have sub : Z ⊆ Y := by
      intro i iz
      apply Classical.byContradiction
      intro iy
      have perm := List.perm_cons_erase vy
      have other := closed _ _ _ _ (Equal.tailValid val) vz perm iz iy
      have pos := Lower.Pair.touch_replace (free _ (.head _)) (Equal.headValid val) perm i
      exact iy ((zero_unique one _ _ (Equal.addValid other pos) val).subset (.head _))
    apply Classical.byContradiction
    intro miss
    have len := (List.nodup_cons.mpr ⟨miss,vz.1⟩).length_le_of_subset
      (List.cons_subset.mpr ⟨vy,sub⟩)
    rw [List.length_cons,vz.2.2.1,val.2.2.1] at len
    omega
  exact .leaf (fun _ _ => Lower.Pair.closed_unique closed (fun _ hx => hx.1) all)

/-- If it takes more than j tests to solve the projection onto the
    extra labels, the original tree isolates a base with at most
    h-(j+1) positive labels. In particular, h must be at least j+1. -/
theorem project (t : Tree b h P) (nd : U.Nodup)
    (well : Uniform U s R F) (fa : F A) (extra : Expands U k R F P)
    (hard : ¬ Solve b j (avoid U A) k R) :
    Isolates F (j+1) h := by
  induction t generalizing F A U R j with
  | leaf one =>
    apply False.elim
    apply hard
    exact .leaf (fun _ _ x y => append_cancel (one _ _ (extra _ _ fa x) (extra _ _ fa y)))
  | @ask b c h P q cost small no yes ihNo ihYes =>
    by_cases met : ∃ v ∈ q, ∃ B, F B ∧ v ∈ B
    · obtain ⟨v,vq,B,fb,vb⟩ := met
      apply mark (v := v)
      refine ihYes (A := B) (R := R) nd (fun _ m => well _ m.1) ⟨fb,vb⟩ ?_ ?_
      · intro X Y fx vy
        exact ⟨extra _ _ fx.1 vy,v,List.mem_append.mpr (.inl fx.2),vq⟩
      · exact fun s => hard (change_base nd well fa fb (Tree.weaken s cost))
    have miss (X) (fx : F X) : ¬ Touch q X :=
      fun ⟨i,ix,iq⟩ => met ⟨i,iq,X,fx,ix⟩
    have posWell : Uniform U s (q::R) F := by
      intro X fx
      obtain ⟨nx,sx,lx,px⟩ := well _ fx
      refine ⟨nx,sx,lx,?_⟩
      intro p m
      rcases List.mem_cons.mp m with rfl | prev
      · exact miss _ fx
      · exact px _ prev
    have pos : Expands U k (q::R) F (fun Z => P Z ∧ Touch q Z) := by
      intro X Y fx vy
      obtain ⟨i,iy,iq⟩ := Equal.headValid vy
      exact ⟨extra _ _ fx (Equal.tailValid vy),i,List.mem_append.mpr (.inr iy),iq⟩
    have negWell : Uniform (avoid U q) s R F := by
      intro X fx
      obtain ⟨nx,sx,lx,px⟩ := well _ fx
      exact ⟨nx,fun i ix => mem_diff.mpr ⟨sx ix,fun iq => miss _ fx ⟨i,ix,iq⟩⟩,lx,px⟩
    have neg : Expands (avoid U q) k R F (fun Z => P Z ∧ ¬ Touch q Z) := by
      intro X Y fx vy
      obtain ⟨val,out⟩ := avoid_iff.mp vy
      refine ⟨extra _ _ fx val,?_⟩
      rintro ⟨i,im,iq⟩
      exact (List.mem_append.mp im).elim (fun m => miss _ fx ⟨i,m,iq⟩)
        (fun m => out ⟨i,m,iq⟩)
    have nd' : (avoid U q).Nodup := nd.sublist (List.filter_sublist ..)
    cases j with
    | succ j =>
      by_cases y : Solve c j (avoid U A) k (q::R)
      · refine lift (ihNo nd' negWell fa neg (j := j) ?_) (by omega)
        intro n
        apply hard
        exact .ask q cost small (Tree.mono n (fun _ f => avoid_iff.mpr f))
          (Tree.mono y (fun _ f => Equal.addValid f.1 f.2))
      · exact lift (ihYes nd posWell fa pos y) (by omega)
    | zero =>
      by_cases y : Solve c 0 (avoid U A) k (q::R)
      · by_cases live : ∃ Y, Valid (avoid U A) k (q::R) Y
        · obtain ⟨Y,val⟩ := live
          have common := common_positive posWell hard y val
          refine lift (fixed (Y := Y) yes ⟨_,fa⟩ ?_) (by omega)
          intro X fx
          refine ⟨?_,pos _ _ fx (common _ fx)⟩
          rintro ⟨i,ix,iy⟩
          exact (mem_diff.mp ((common _ fx).2.1 iy)).2 ix
        · refine lift (ihNo nd' negWell fa neg (j := 0) ?_) (by omega)
          intro n
          apply hard
          apply Tree.weaken _ cost
          exact Tree.mono n (fun Y vy => avoid_iff.mpr
            ⟨vy,fun hit => live ⟨Y,Equal.addValid vy hit⟩⟩)
      · exact lift (ihYes nd posWell fa pos y) (by omega)

private theorem first {p : Nat → Prop} (lo : ¬ p 0) (hi : p h) :
    ∃ j, ¬ p j ∧ p (j+1) := by
  induction h with
  | zero => exact False.elim (lo hi)
  | succ h ih =>
    by_cases prev : p h
    · exact ih prev
    · exact ⟨h,prev,hi⟩

/-- The projected solution and an isolating list can be paid for out of
    the original height. The positive constraints R may overlap. -/
theorem separated (t : Tree b h P) (nd : U.Nodup)
    (well : Uniform U s R F) (fa : F A) (extra : Expands U k R F P)
    (many : ¬ Solve b 0 (avoid U A) k R) :
    ∃ j, Solve b j (avoid U A) k R ∧ Isolates F j h := by
  have hi : Solve b h (avoid U A) k R := by
    apply Classical.byContradiction
    intro fail
    obtain ⟨K,X,_,_,size,_⟩ := project t nd well fa extra fail
    omega
  obtain ⟨j,fail,ok⟩ := first (p := fun j => Solve b j (avoid U A) k R) many hi
  exact ⟨j+1,ok,project t nd well fa extra fail⟩

private theorem nontrivial {m : Nat} (pos : 1 ≤ k) (lt : k < m) :
    ¬ Solvable b m k 0 := by
  cases k with
  | zero => omega
  | succ k =>
    intro sol
    have left : Valid (List.range m) (k+1) [] (List.range (k+1)) := by
      refine ⟨List.nodup_range,?_,List.length_range,by simp⟩
      exact fun _ mem => List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp mem) lt)
    have right : Valid (List.range m) (k+1) [] ((k+1) :: List.range k) := by
      refine ⟨List.nodup_cons.mpr ⟨by simp,List.nodup_range⟩,
        List.cons_subset.mpr ⟨List.mem_range.mpr lt,?_⟩,by simp,by simp⟩
      exact fun _ mem => List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp mem) (by omega))
    exact Nat.lt_irrefl _ (List.mem_range.mp ((zero_unique sol _ _ right left).subset (.head _)))

/-- The kth upper shadow of F requires the sum of two costs. The tree
    only has to distinguish unions, even if a union is represented
    by several different bases. -/
theorem upper_shadow (t : Tree b h P) (nd : U.Nodup)
    (well : Uniform U s [] F) (live : ∃ A, F A)
    (space : s+k < U.length) (extra : Expands U k [] F P) :
    ∃ j, Solvable b (U.length-s) k j ∧ Isolates F j h := by
  cases k with
  | zero =>
    refine ⟨0,emptyBad _ _ _,fixed (Y := []) t live ?_⟩
    intro A fa
    exact ⟨by simp [Touch],extra A [] fa (by simp [Valid])⟩
  | succ k =>
    obtain ⟨A,fa⟩ := live
    have good := well _ fa
    have size := Equal.avoid_len nd good.1 good.2.1
    rw [good.2.2.1] at size
    have nd' : (avoid U A).Nodup := nd.sublist (List.filter_sublist ..)
    have equiv (j : Nat) :
        Solve b j (avoid U A) (k+1) [] ↔ Solvable b (U.length-s) (k+1) j := by
      rw [Equal.full_iff nd',show (avoid U A).length = U.length-s by omega]
    have fail : ¬ Solve b 0 (avoid U A) (k+1) [] :=
      fun h => nontrivial (by omega) (by omega) ((equiv _).mp h)
    obtain ⟨j,sol,iso⟩ := separated t nd well fa extra fail
    exact ⟨j,(equiv _).mp sol,iso⟩

/-- A lower bound for the minimum length of an isolating list. -/
def IsolationBound (F : List Nat → Prop) (r : Nat) : Prop :=
  ∀ K A : List Nat, F A → K ⊆ A → (∀ B, F B → K ⊆ B → A ⊆ B) → r ≤ K.length

/-- From h tests on the shadow obtain h-r tests on the extra labels. -/
theorem additive {r : Nat} (t : Tree b h P) (nd : U.Nodup)
    (well : Uniform U s [] F) (live : ∃ A, F A)
    (space : s+k < U.length) (extra : Expands U k [] F P)
    (price : IsolationBound F r) :
    r ≤ h ∧ Solvable b (U.length-s) k (h-r) := by
  obtain ⟨j,sol,K,A,fa,sub,size,uniq⟩ := upper_shadow t nd well live space extra
  have := price K A fa sub uniq
  exact ⟨by omega,sol.lift (by omega)⟩

/-- The unrestricted adaptive version, in the Boolean mask model. -/
theorem unrestricted {r : Nat} (t : Lower.Tree h P) (nd : U.Nodup)
    (well : Uniform U s [] F) (live : ∃ A, F A)
    (space : s+k < U.length) (extra : Expands U k [] F P)
    (price : IsolationBound F r) :
    r ≤ h ∧ HHW.Solvable (U.length-s) k (h-r) := by
  obtain ⟨le,sol⟩ := additive (Tree.of_plain t) nd well live space extra price
  exact ⟨le,sol.forget⟩

#print axioms project
#print axioms separated
#print axioms upper_shadow
#print axioms additive
#print axioms unrestricted

end HHW.Budget.Shadow
