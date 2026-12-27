import Star

/-!
# An exact criterion for the realization condition in Star.compress

The support of a family is the union of its candidates. If a missed pool
contains every new label from every other candidate, the final exchange
needs no special label in that pool. This file also gives an executable
test for support in the case of at most d positive pools.
-/

namespace HHW.Star

open Lower

variable {a b d h j : Nat} {T U V W X Y p : List Nat} {R A S : List (List Nat)}
  {P : List Nat → Prop}

/-- If X misses p, all labels added by another candidate must belong to p. -/
def Saturated (P : List Nat → Prop) (p : List Nat) : Prop :=
  ∀ X Y j, P X → P Y → ¬ Touch p X → j ∈ Y → j ∉ X → j ∈ p

/-- The labels that can actually be used by the simulation. -/
def Exchanges (T : List Nat) (P : List Nat → Prop) (A : List (List Nat)) : Prop :=
  ∀ X Y j, P X → P Y → j ∉ X → (j ∈ T ∨ (T ⊆ X ∧ j ∈ Y)) →
    ∀ p ∈ A, ¬ Touch p X → j ∈ p

def ExchangeCriterion (V : List Nat) (P : List Nat → Prop)
    (A : List (List Nat)) : Prop :=
  ∀ p ∈ A, Saturated P p ∨ ∃ b ∈ V, b ∈ p ∧ Safe P A b

/-- The set of all safe labels is a witness whenever any witness exists. -/
theorem exchanges_iff :
    (∃ T, T ⊆ V ∧ Exchanges T P A) ↔ ExchangeCriterion V P A := by
  classical
  constructor
  · rintro ⟨T,tv,exchange⟩ p hp
    by_cases usable : ∃ b ∈ V, b ∈ p ∧ Safe P A b
    · exact .inr usable
    left
    intro X Y j hx hy miss jy jx
    have all : T ⊆ X := by
      intro b bt
      apply Classical.byContradiction
      intro bx
      have safe : Safe P A b :=
        fun Z hz q hq off bz => exchange Z Z b hz hz bz (.inl bt) q hq off
      exact usable ⟨b,tv bt,safe X hx p hp miss bx,safe⟩
    exact exchange X Y j hx hy jx (.inr ⟨all,jy⟩) p hp miss
  · intro valid
    let T := V.filter fun b => decide (Safe P A b)
    have mem (i) : i ∈ T ↔ i ∈ V ∧ Safe P A i := by simp [T]
    refine ⟨T,fun i it => ((mem i).mp it).1,?_⟩
    intro X Y j hx hy jx choice p hp off
    rcases choice with jt | ⟨done,jy⟩
    · exact ((mem j).mp jt).2 X hx p hp off jx
    rcases valid p hp with sat | ⟨b,bv,bp,safe⟩
    · exact sat X Y j hx hy off jy jx
    · exact False.elim (off ⟨b,done ((mem b).mpr ⟨bv,safe⟩),bp⟩)

/-- In the testing model, Exchanges is precisely the alternative
realization condition, assuming the unaffected constraints are kept. -/
theorem alternatives_iff (hu : U.Nodup) (sub : T ⊆ U.erase a)
    (keep : ∀ X, Valid (U.erase a) d S X → ∀ r ∈ R, Touch r X) :
    Alternatives T (Valid (U.erase a) d S) (Valid U (d+1) (incident a A ++ R)) ↔
    Exchanges T (Valid (U.erase a) d S) A := by
  have inc (X Y j) (_ : Valid (U.erase a) d S X) (hy : Valid (U.erase a) d S Y)
      (c : j ∈ T ∨ (T ⊆ X ∧ j ∈ Y)) : j ∈ U.erase a :=
    c.elim (fun jt => sub jt) (fun h => hy.2.1 h.2)
  constructor
  · intro alts X Y j hx hy jx choice p hp off
    have hit := alts X Y j hx hy jx choice
    have yes : Touch (a :: p) (j :: X) :=
      hit.2.2.2 _ (List.mem_append.mpr (.inl (List.mem_map_of_mem hp)))
    have ax : a ∉ X := fun m => (hu.mem_erase_iff.mp (hx.2.1 m)).1 rfl
    have ja : j ≠ a := (hu.mem_erase_iff.mp (inc X Y j hx hy choice)).1
    rcases Pair.touch_cons.mp yes with jp | old
    · exact (List.mem_cons.mp jp).resolve_left ja
    · exact False.elim ((Pair.cons_touch.mp old).elim ax off)
  · intro rule X Y j hx hy jx choice
    refine ⟨List.nodup_cons.mpr ⟨jx,hx.1⟩,List.cons_subset.mpr
      ⟨List.mem_of_mem_erase (inc X Y j hx hy choice),hx.2.1.trans List.erase_subset⟩,
      by simp [hx.2.2.1],?_⟩
    intro q hq
    rcases List.mem_append.mp hq with ap | rq
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ap
      by_cases hit : Touch p X
      · exact Pair.touch_cons.mpr (.inr (Pair.cons_touch.mpr (.inr hit)))
      · exact ⟨j,List.mem_cons_self,.tail _ (rule X Y j hx hy jx choice p hp hit)⟩
    · exact Pair.touch_cons.mpr (.inr (keep X hx q rq))

theorem delete_of_exchanges (hu : U.Nodup) (au : a ∈ U)
    (keep : ∀ X, Valid (U.erase a) d S X → ∀ r ∈ R, Touch r X)
    (can : ExchangeCriterion (U.erase a) (Valid (U.erase a) d S) A)
    (tree : Solve h U (d+1) (incident a A ++ R)) :
    Solve (h-1) (U.erase a) d S := by
  obtain ⟨T,sub,exch⟩ := exchanges_iff.mpr can
  have out : a ∉ T := fun m => (hu.mem_erase_iff.mp (sub m)).1 rfl
  have fresh (X) (hx : Valid (U.erase a) d S X) : a ∉ X :=
    fun m => (hu.mem_erase_iff.mp (hx.2.1 m)).1 rfl
  refine compress tree out (fun X hx => hx.1) fresh
    ((alternatives_iff hu sub keep).mpr exch) ?_
  intro X hx
  refine ⟨List.nodup_cons.mpr ⟨fresh X hx,hx.1⟩,
    List.cons_subset.mpr ⟨au,hx.2.1.trans List.erase_subset⟩,by simp [hx.2.2.1],?_⟩
  intro q hq
  rcases List.mem_append.mp hq with ap | rq
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ap
    exact ⟨a,List.mem_cons_self,List.mem_cons_self⟩
  · exact Pair.touch_cons.mpr (.inr (keep X hx q rq))

/-- The number of positive pools containing a label. -/
def frequency (S : List (List Nat)) (i : Nat) : Nat :=
  S.countP (fun r => decide (i ∈ r))

/-- A support bound. It is exact for nonempty candidate families when
there are at most d positive pools. -/
def support (V : List Nat) (d : Nat) (S : List (List Nat)) : List Nat :=
  V.filter fun i => decide (0 < frequency S i) || decide (S.length ≠ d) ||
    V.any (fun j => decide (1 < frequency S j))

private theorem support_spec :
    b ∈ support V d S ↔ b ∈ V ∧
    (0 < frequency S b ∨ S.length ≠ d ∨ ∃ j ∈ V, 1 < frequency S j) := by
  simp [support,or_assoc]

private def incidences (S : List (List Nat)) (X : List Nat) : Nat :=
  (X.map (frequency S)).sum

private theorem incidences_cons :
    incidences (p :: S) X =
      incidences S X + X.countP (fun b => decide (b ∈ p)) := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    change frequency (p :: S) i + incidences (p :: S) X =
      frequency S i + incidences S X + _
    rw [ih,List.countP_cons]
    unfold frequency
    rw [List.countP_cons]
    omega

private theorem incidences_lower (hit : ∀ p ∈ S, Touch p X) :
    S.length ≤ incidences S X := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons p S ih =>
    obtain ⟨b,bx,bp⟩ := hit p List.mem_cons_self
    have lower := ih (fun q hq => hit q (.tail _ hq))
    have pos : 0 < X.countP (fun j => decide (j ∈ p)) :=
      List.countP_pos_iff.mpr ⟨b,bx,by simp [bp]⟩
    rw [incidences_cons,List.length_cons]
    omega

private theorem incidences_upper (single : ∀ i ∈ X, frequency S i ≤ 1) :
    incidences S X ≤ X.length ∧
      (X.length ≤ incidences S X → ∀ i ∈ X, 0 < frequency S i) := by
  induction X with
  | nil => simp [incidences]
  | cons i X ih =>
    obtain ⟨le,full⟩ := ih (fun j jx => single j (.tail _ jx))
    have small := single i List.mem_cons_self
    change frequency S i + incidences S X ≤ X.length+1 ∧
      (X.length+1 ≤ frequency S i + incidences S X → _)
    refine ⟨by omega,?_⟩
    intro high j hj
    rcases List.mem_cons.mp hj with rfl | jx
    · omega
    · exact full (by omega) j jx

theorem valid_supported (hx : Valid V d S X) : X ⊆ support V d S := by
  intro b bx
  refine support_spec.mpr ⟨hx.2.1 bx,?_⟩
  by_cases eq : S.length = d
  · by_cases multi : ∃ j ∈ V, 1 < frequency S j
    · exact .inr (.inr multi)
    have small : ∀ i ∈ X, frequency S i ≤ 1 :=
      fun i ix => Nat.le_of_not_gt (fun gt => multi ⟨i,hx.2.1 ix,gt⟩)
    have lower := incidences_lower hx.2.2.2
    rw [eq,←hx.2.2.1] at lower
    exact .inl ((incidences_upper small).2 lower b bx)
  · exact .inr (.inl eq)

/-- Start with a set W containing b and add at most one label per row
not already met by b. -/
private theorem choose_cover (can : ∀ r ∈ S, Touch r V)
    (nw : W.Nodup) (wv : W ⊆ V) (bw : b ∈ W) :
    ∃ X, X.Nodup ∧ W ⊆ X ∧ X ⊆ V ∧
      X.length + frequency S b ≤ W.length + S.length ∧ ∀ r ∈ S, Touch r X := by
  induction S with
  | nil => exact ⟨W,nw,List.Subset.refl _,wv,by simp [frequency]⟩
  | cons p S ih =>
    obtain ⟨X,nx,wx,xv,len,ok⟩ := ih (fun q hq => can q (.tail _ hq))
    by_cases hit : Touch p X
    · refine ⟨X,nx,wx,xv,?_,?_⟩
      · simp only [frequency,List.countP_cons,List.length_cons] at len ⊢
        split <;> omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | mem
        · exact hit
        · exact ok q mem
    obtain ⟨j,jv,jp⟩ := can p List.mem_cons_self
    have jx : j ∉ X := fun m => hit ⟨j,m,jp⟩
    have bp : b ∉ p := fun m => hit ⟨b,wx bw,m⟩
    refine ⟨j :: X,List.nodup_cons.mpr ⟨jx,nx⟩,fun i iw => .tail _ (wx iw),
      List.cons_subset.mpr ⟨jv,xv⟩,?_,?_⟩
    · simp [frequency,bp] at len ⊢
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact ⟨j,List.mem_cons_self,jp⟩
      · exact Pair.touch_cons.mpr (.inr (ok q mem))

private theorem fill {k : Nat} (nv : V.Nodup) (nx : X.Nodup)
    (sub : X ⊆ V) (fit : X.length + k ≤ V.length) :
    ∃ Y, Y.Nodup ∧ X ⊆ Y ∧ Y ⊆ V ∧ Y.length = X.length + k := by
  induction k with
  | zero => exact ⟨X,nx,List.Subset.refl _,sub,rfl⟩
  | succ k ih =>
    obtain ⟨Y,ny,xy,yv,len⟩ := ih (by omega)
    have more : ∃ i ∈ V, i ∉ Y := by
      apply Classical.byContradiction
      intro none
      have vy : V ⊆ Y :=
        fun j jv => Classical.byContradiction (fun jy => none ⟨j,jv,jy⟩)
      have le := nv.length_le_of_subset vy
      omega
    obtain ⟨i,iv,iy⟩ := more
    exact ⟨i :: Y,List.nodup_cons.mpr ⟨iy,ny⟩,fun j jx => .tail _ (xy jx),
      List.cons_subset.mpr ⟨iv,yv⟩,by simp [len,Nat.add_assoc]⟩

/-- Every label in the computed support occurs in some valid candidate,
assuming one such candidate exists and there are at most d pools. -/
theorem support_iff (hv : V.Nodup) (few : S.length ≤ d) (hx : Valid V d S X) :
    b ∈ support V d S ↔ ∃ Y, Valid V d S Y ∧ b ∈ Y := by
  refine ⟨?_,fun ⟨_,hy,by'⟩ => valid_supported hy by'⟩
  intro member
  obtain ⟨bv,reason⟩ := support_spec.mp member
  have fit : d ≤ V.length := hx.2.2.1 ▸ hx.1.length_le_of_subset hx.2.1
  have start : ∃ W j, W.Nodup ∧ W ⊆ V ∧ b ∈ W ∧ j ∈ W ∧
      W.length + S.length ≤ d + frequency S j := by
    have one : 1 + S.length ≤ d + frequency S b →
        ∃ W j, W.Nodup ∧ W ⊆ V ∧ b ∈ W ∧ j ∈ W ∧
          W.length + S.length ≤ d + frequency S j :=
      fun le => ⟨[b], b, by simp, by simp [bv], by simp, by simp, le⟩
    rcases reason with pos | ne | ⟨j,jv,twice⟩
    · exact one (by omega)
    · exact one (by omega)
    · by_cases eq : b = j
      · subst j
        exact one (by omega)
      exact ⟨[b,j],j,by simp [eq],by simp [bv,jv],by simp,by simp,by simp; omega⟩
  obtain ⟨W,j,nw,wv,bw,jw,sz⟩ := start
  have can : ∀ p ∈ S, Touch p V := by
    intro p hp
    obtain ⟨k,kx,kp⟩ := hx.2.2.2 p hp
    exact ⟨k,hx.2.1 kx,kp⟩
  obtain ⟨Z,nz,wz,zv,cap,hit⟩ := choose_cover can nw wv jw
  obtain ⟨Y,ny,zy,yv,len⟩ := fill (k := d - Z.length) hv nz zv (by omega)
  refine ⟨Y,⟨ny,yv,by omega,?_⟩,zy (wz bw)⟩
  intro p hp
  obtain ⟨k,kz,kp⟩ := hit p hp
  exact ⟨k,zy kz,kp⟩

private theorem out_spec : b ∈ avoid V p ↔ b ∈ V ∧ b ∉ p := by simp [avoid]

/-- At most d supported labels outside a pool suffice for saturation. -/
theorem saturation_of_support (fit : (avoid (support V d S) p).length ≤ d) :
    Saturated (Valid V d S) p := by
  intro X Y j hx hy miss jy jx
  apply Classical.byContradiction
  intro jp
  have dis : j :: X ⊆ avoid (support V d S) p :=
    List.cons_subset.mpr ⟨out_spec.mpr ⟨valid_supported hy jy,jp⟩,
      fun i ix => out_spec.mpr ⟨valid_supported hx ix,fun ip => miss ⟨i,ix,ip⟩⟩⟩
  have le := (List.nodup_cons.mpr ⟨jx,hx.1⟩).length_le_of_subset dis
  rw [List.length_cons,hx.2.2.1] at le
  omega

theorem saturation_iff (hv : V.Nodup) (few : S.length ≤ d) :
    Saturated (Valid V d S) p ↔
      forced V d S p = true ∨ (avoid (support V d S) p).length ≤ d := by
  constructor
  · intro sat
    by_cases ok : forced V d S p = true
    · exact .inl ok
    have miss : ∃ X, Valid V d S X ∧ ¬ Touch p X := by
      apply Classical.byContradiction
      intro none
      apply ok
      apply (forced_iff hv few).mpr
      exact fun X hx => Classical.byContradiction (fun off => none ⟨X,hx,off⟩)
    obtain ⟨X,hx,off⟩ := miss
    have bound : avoid (support V d S) p ⊆ X := by
      intro b out
      obtain ⟨inW,bp⟩ := out_spec.mp out
      obtain ⟨Y,hy,by'⟩ := (support_iff hv few hx).mp inW
      exact Classical.byContradiction (fun bx => bp (sat X Y b hx hy off by' bx))
    have nw : (support V d S).Nodup := hv.filter _
    have nd : (avoid (support V d S) p).Nodup := nw.filter _
    exact .inr (hx.2.2.1 ▸ nd.length_le_of_subset bound)
  · rintro (ok | fit)
    · exact fun _ _ _ hx _ off => False.elim (off (forced_sound ok hx))
    · exact saturation_of_support fit

/-- The only extra disjunct over check is the support bound. -/
def checkExchange (V : List Nat) (d : Nat) (S A R : List (List Nat)) : Bool :=
  let safe := V.filter fun b => A.all fun p => decide (b ∈ p) || forced V d S (b :: p)
  let W := support V d S
  R.all (forced V d S) &&
    A.all (fun p => forced V d S p || decide ((avoid W p).length ≤ d) ||
      p.any (fun b => decide (b ∈ safe)))

private theorem checkExchange_spec :
    checkExchange V d S A R = true ↔
      (∀ r ∈ R, forced V d S r = true) ∧
      (∀ p ∈ A, (forced V d S p = true ∨ (avoid (support V d S) p).length ≤ d) ∨
        ∃ b ∈ p, b ∈ V ∧ ∀ q ∈ A, b ∈ q ∨ forced V d S (b :: q) = true) := by
  simp [checkExchange]

theorem checkExchange_sound (yes : checkExchange V d S A R = true) :
    (∀ X, Valid V d S X → ∀ r ∈ R, Touch r X) ∧ ExchangeCriterion V (Valid V d S) A := by
  obtain ⟨preserve,rescue⟩ := checkExchange_spec.mp yes
  refine ⟨fun _ hx r hr => forced_sound (preserve r hr) hx, ?_⟩
  intro p hp
  rcases rescue p hp with (ok | fit) | ⟨b,bp,bv,more⟩
  · exact .inl (fun _ _ _ hx _ off => False.elim (off (forced_sound ok hx)))
  · exact .inl (saturation_of_support fit)
  refine .inr ⟨b,bv,bp,?_⟩
  intro X hx q hq miss bx
  rcases more q hq with bq | ok
  · exact bq
  · exact False.elim ((Pair.cons_touch.mp (forced_sound ok hx)).elim bx miss)

/-- No bound on the number of pools is required for a successful check. -/
theorem delete_exchange_checked (hu : U.Nodup) (au : a ∈ U)
    (yes : checkExchange (U.erase a) d S A R = true)
    (tree : Solve h U (d+1) (incident a A ++ R)) :
    Solve (h-1) (U.erase a) d S :=
  delete_of_exchanges hu au (checkExchange_sound yes).1 (checkExchange_sound yes).2 tree

theorem checkExchange_iff (hv : V.Nodup) (few : S.length ≤ d) :
    checkExchange V d S A R = true ↔
      (∀ X, Valid V d S X → ∀ r ∈ R, Touch r X) ∧
        (∃ T, T ⊆ V ∧ Exchanges T (Valid V d S) A) := by
  rw [exchanges_iff]
  refine ⟨checkExchange_sound, ?_⟩
  rintro ⟨keep,can⟩
  apply checkExchange_spec.mpr
  refine ⟨fun r hr => (forced_iff hv few).mpr (fun X hx => keep X hx r hr),?_⟩
  intro p hp
  rcases can p hp with sat | ⟨b,bv,bp,safe⟩
  · exact .inl ((saturation_iff hv few).mp sat)
  refine .inr ⟨b,bp,bv,?_⟩
  intro q hq
  by_cases bq : b ∈ q
  · exact .inl bq
  right
  apply (forced_iff hv few).mpr
  intro X hx
  apply Pair.cons_touch.mpr
  by_cases hit : Touch q X
  · exact .inr hit
  · exact .inl (Classical.byContradiction (fun bx => bq (safe X hx q hq hit bx)))

/-- With all affected pools placed in A, this tests exactly the two
realization hypotheses of compress for some fixed label set. -/
theorem realizations_iff (hu : U.Nodup) (au : a ∈ U)
    (other : ∀ r ∈ R, a ∉ r) (few : S.length ≤ d) :
    checkExchange (U.erase a) d S A R = true ↔
      (∀ X, Valid (U.erase a) d S X → Valid U (d+1) (incident a A ++ R) (a :: X)) ∧
        (∃ T, T ⊆ U.erase a ∧ Alternatives T (Valid (U.erase a) d S)
          (Valid U (d+1) (incident a A ++ R))) := by
  rw [checkExchange_iff (hu.erase a) few]
  constructor
  · rintro ⟨keep,T,sub,exchange⟩
    refine ⟨?_,T,sub,(alternatives_iff hu sub keep).mpr exchange⟩
    intro X hx
    have ax : a ∉ X := fun m => (hu.mem_erase_iff.mp (hx.2.1 m)).1 rfl
    refine ⟨List.nodup_cons.mpr ⟨ax,hx.1⟩,
      List.cons_subset.mpr ⟨au,hx.2.1.trans List.erase_subset⟩,by simp [hx.2.2.1],?_⟩
    intro q hq
    rcases List.mem_append.mp hq with ap | rq
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ap
      exact ⟨a,List.mem_cons_self,List.mem_cons_self⟩
    · exact Pair.touch_cons.mpr (.inr (keep X hx q rq))
  · rintro ⟨left,T,sub,alts⟩
    have keep : ∀ X, Valid (U.erase a) d S X → ∀ r ∈ R, Touch r X := by
      intro X hx r hr
      have hit := (left X hx).2.2.2 r (List.mem_append.mpr (.inr hr))
      exact (Pair.touch_cons.mp hit).resolve_left (other r hr)
    exact ⟨keep,T,sub,(alternatives_iff hu sub keep).mp alts⟩

/- The two retained pools 123 and 45 leave only six candidates.
Only 1 is safe. The residual pool 234 can be missed by 15, whose
differences from all other candidates lie in 234. -/
example : check [1,2,3,4,5,6] 2 [[1,2,3],[4,5]] [[1],[2,3,4]] [[1,2,3],[4,5]]
    = false := by decide

example : checkExchange [1,2,3,4,5,6] 2 [[1,2,3],[4,5]] [[1],[2,3,4]] [[1,2,3],[4,5]]
    = true := by decide

example (tree : Solve h [0,1,2,3,4,5,6] 3 [[0,1],[0,2,3,4],[1,2,3],[4,5]]) :
    Solve (h-1) [1,2,3,4,5,6] 2 [[1,2,3],[4,5]] :=
  delete_exchange_checked (a := 0) (U := [0,1,2,3,4,5,6]) (A := [[1],[2,3,4]])
    (R := [[1,2,3],[4,5]]) (by decide) (by decide) (by decide) tree

/-- The more permissive check accepts every success of the basic check,
including inputs with more than d constraints. -/
theorem check_implies_exchange (ok : check V d S A R = true) :
    checkExchange V d S A R = true := by
  simp [check] at ok
  apply checkExchange_spec.mpr
  refine ⟨ok.1,?_⟩
  intro p hp
  rcases ok.2 p hp with forced | safe
  · exact .inl (.inl forced)
  · exact .inr safe

private theorem adding_label (hv : V.Nodup) (bv : b ∈ V) (bp : b ∉ p) :
    (avoid V (b :: p)).length + 1 = (avoid V p).length := by
  have nd : (avoid V (b :: p)).Nodup := hv.filter _
  have fresh : b ∉ avoid V (b :: p) :=
    fun m => (out_spec.mp m).2 List.mem_cons_self
  have np : (avoid V p).Nodup := hv.filter _
  have same : (b :: avoid V (b :: p)).Perm (avoid V p) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨fresh,nd⟩) np).mpr
    intro i
    by_cases eq : i = b
    · subst i
      simp [avoid,bv,bp]
    · simp [avoid,eq]
  exact same.length_eq

/-- With no constraints remaining and at least one reduced defective,
the realization rule works exactly when all nonautomatic incident pools
share a second label, or there are no such pools. -/
theorem unconstrained_iff (hv : V.Nodup) (hd : 0 < d) :
    checkExchange V d [] A [] = true ↔
      (∀ p ∈ A, (avoid V p).length ≤ d) ∨
      (∃ b ∈ V, ∀ p ∈ A, d < (avoid V p).length → b ∈ p) := by
  have full : support V d [] = V := by
    unfold support
    apply List.filter_eq_self.mpr
    intro i _
    simp [Ne.symm (Nat.ne_of_gt hd)]
  have simple (p) : forced V d [] p = true ↔ (avoid V p).length < d := by
    simp [forced]
  rw [checkExchange_spec,full]
  constructor
  · rintro ⟨_,ok⟩
    by_cases active : ∃ p ∈ A, d < (avoid V p).length
    · right
      obtain ⟨p,hp,large⟩ := active
      have impossible : ¬ (forced V d [] p = true ∨ (avoid V p).length ≤ d) := by
        rw [simple]
        omega
      obtain ⟨b,_,bv,safe⟩ := (ok p hp).resolve_left impossible
      refine ⟨b,bv,?_⟩
      intro q hq gt
      by_cases bq : b ∈ q
      · exact bq
      have size := adding_label hv bv bq
      have small := (simple _).mp ((safe q hq).resolve_left bq)
      omega
    · exact .inl (fun p hp => Nat.le_of_not_gt (fun gt => active ⟨p,hp,gt⟩))
  · intro can
    refine ⟨by simp,?_⟩
    intro p hp
    by_cases small : (avoid V p).length ≤ d
    · exact .inl (.inr small)
    obtain ⟨b,bv,common⟩ := can.resolve_left (fun all => small (all p hp))
    refine .inr ⟨b,common p hp (Nat.lt_of_not_ge small),bv,?_⟩
    intro q hq
    by_cases bq : b ∈ q
    · exact .inl bq
    have cap : (avoid V q).length ≤ d :=
      Nat.le_of_not_gt (fun gt => bq (common q hq gt))
    have size := adding_label hv bv bq
    right
    apply (simple _).mpr
    omega

#print axioms unconstrained_iff
#print axioms check_implies_exchange

#print axioms checkExchange_iff
#print axioms realizations_iff
#print axioms delete_exchange_checked

#print axioms support_iff
#print axioms saturation_iff

#print axioms exchanges_iff
#print axioms alternatives_iff
#print axioms delete_of_exchanges
#print axioms valid_supported

end HHW.Star
