import Lower.Pair

/-!
# Deleting a label shared by positive pools

A fixed transversal of the pools after deletion suffices. The reduced
problem keeps the unaffected pools. For each affected residual pool A and
each transversal element b outside A, it asks that b :: A be positive.

The first theorem concerns arbitrary candidate predicates and does not
require fixed cardinality. The later theorems specialize it to OR testing.
-/

namespace HHW.Star

open Lower

variable {a b d h : Nat} {T U X Y q : List Nat} {R A : List (List Nat)}
  {P Q : List Nat → Prop}

/-- Alternatives in the larger family. A missing transversal label can
replace the deleted defective. Once the transversal lies in X, an item
from a different candidate may replace that defective. -/
def Alternatives (T : List Nat) (P Q : List Nat → Prop) : Prop :=
  ∀ X Y j, P X → P Y → j ∉ X → (j ∈ T ∨ (T ⊆ X ∧ j ∈ Y)) → Q (j :: X)

private theorem orientation (alts : Alternatives T P Q)
    (left : ∀ X, P X → Q (a :: X)) (hx : P X) (bt : b ∈ T) :
    Q (Pair.turn a b X) := by
  by_cases bx : b ∈ X
  · simpa only [Pair.turn, if_pos bx] using left X hx
  · simp only [Pair.turn, if_neg bx]
    exact alts X X b hx hx bx (.inl bt)

/-- At the last test, if it touches neither the deleted label nor the
transversal, all compressed candidates coincide. -/
private theorem final_subset (out : a ∉ T) (aq : a ∉ q)
    (away : ∀ b ∈ T, b ∉ q)
    (no : Tree 0 (fun X => Q X ∧ ¬ Touch q X))
    (yes : Tree 0 (fun X => Q X ∧ Touch q X))
    (fresh : ∀ X, P X → a ∉ X) (alts : Alternatives T P Q)
    (left : ∀ X, P X → Q (a :: X))
    (hx : P X) (hy : P Y) : Y ⊆ X := by
  have all : T ⊆ X := by
    intro b bt
    have ne : a ≠ b := fun e => out (e ▸ bt)
    exact Pair.last_query ne aq (away b bt) (fresh X hx) no yes
      (left X hx) (orientation alts left hx bt)
  intro j jy
  by_cases jx : j ∈ X
  · exact jx
  exfalso
  have alt := alts X Y j hx hy jx (.inr ⟨all, jy⟩)
  have absent : a ∉ j :: X := by
    intro m
    rcases List.mem_cons.mp m with eq | ax
    · exact fresh Y hy (eq ▸ jy)
    · exact fresh X hx ax
  by_cases jq : j ∈ q
  · have eq := Pair.zero_unique yes
      ⟨left Y hy, Pair.touch_cons.mpr (.inr ⟨j, jy, jq⟩)⟩
      ⟨alt, Pair.touch_cons.mpr (.inl jq)⟩
    exact absent (eq.subset List.mem_cons_self)
  by_cases hit : Touch q X
  · have eq := Pair.zero_unique yes
      ⟨left X hx, Pair.touch_cons.mpr (.inr hit)⟩
      ⟨alt, Pair.touch_cons.mpr (.inr hit)⟩
    exact absent (eq.subset List.mem_cons_self)
  · have eq := Pair.zero_unique no
      ⟨left X hx, by simp [Pair.touch_cons, aq, hit]⟩
      ⟨alt, by simp [Pair.touch_cons, jq, hit]⟩
    exact absent (eq.subset List.mem_cons_self)

/-- A tree on Q pays at least one unit of its budget for the deleted
label whenever the budget is positive. No cardinality condition on P. -/
theorem compress (tree : Tree h Q) (out : a ∉ T)
    (nd : ∀ X, P X → X.Nodup) (fresh : ∀ X, P X → a ∉ X)
    (alts : Alternatives T P Q) (left : ∀ X, P X → Q (a :: X)) :
    Tree (h-1) P := by
  induction tree generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => (one _ _ (left X hx) (left Y hy)).cons_inv)
  | @ask k Q q no yes ihno ihyes =>
    by_cases aq : a ∈ q
    · exact Pair.simulate_a (a := a) yes
        (fun X hx => ⟨left X hx, Pair.touch_cons.mpr (.inl aq)⟩)
    by_cases meet : Touch q T
    · obtain ⟨b, bt, bq⟩ := meet
      have ne : a ≠ b := fun e => out (e ▸ bt)
      exact Pair.simulate_b yes ne fresh
        (fun X hx => ⟨orientation alts left hx bt, Pair.turn_hit bq⟩)
    have away : ∀ b ∈ T, b ∉ q := fun b bt bq => meet ⟨b, bt, bq⟩
    cases k with
    | zero =>
      apply Tree.leaf
      intro X Y hx hy
      apply (List.perm_ext_iff_of_nodup (nd X hx) (nd Y hy)).mpr
      exact fun _ => ⟨fun m => final_subset out aq away no yes fresh alts left hy hx m,
        fun m => final_subset out aq away no yes fresh alts left hx hy m⟩
    | succ k =>
      refine .ask q ?_ ?_
      · refine ihno (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1) ?_
          (fun X hx => ⟨left X hx.1, fun hit => (Pair.touch_cons.mp hit).elim aq hx.2⟩)
        intro X Y j hx hy miss ok
        have jq : j ∉ q :=
          ok.elim (away j) (fun hj m => hy.2 ⟨j, hj.2, m⟩)
        exact ⟨alts X Y j hx.1 hy.1 miss ok,
          fun hit => (Pair.touch_cons.mp hit).elim jq hx.2⟩
      · refine ihyes (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1) ?_
          (fun X hx => ⟨left X hx.1, Pair.touch_cons.mpr (.inr hx.2)⟩)
        intro X Y j hx hy miss ok
        exact ⟨alts X Y j hx.1 hy.1 miss ok, Pair.touch_cons.mpr (.inr hx.2)⟩


/-- An affected pool consists of a deleted centre a and its residual pool p. -/
def incident (a : Nat) (A : List (List Nat)) : List (List Nat) := A.map (a :: ·)

/-- A transversal contains at least one item of every residual pool. -/
def Transversal (T : List Nat) (A : List (List Nat)) : Prop :=
  ∀ p ∈ A, Touch p T

/-- The explicit constraints after deleting the centre. Duplicate and
redundant pools do not change the candidate family. -/
def residual (T : List Nat) (A : List (List Nat)) : List (List Nat) :=
  A.flatMap fun p => (T.filter (fun b => b ∉ p)).map (fun b => b :: p)

/-- A more general semantic condition on a compressed candidate. If an
affected pool is still missed, the transversal contains a good item, and
every such good item lies in that pool. -/
def Protects (T : List Nat) (A : List (List Nat)) (X : List Nat) : Prop :=
  ∀ p ∈ A, ¬ Touch p X →
    (∃ b ∈ T, b ∉ X) ∧ (∀ b ∈ T, b ∉ X → b ∈ p)

variable {S : List (List Nat)} {j : Nat}

theorem protects_iff (cover : Transversal T A) :
    Protects T A X ↔ ∀ p ∈ residual T A, Touch p X := by
  constructor
  · intro ok q hq
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    obtain ⟨bt, off⟩ := List.mem_filter.mp hb
    apply Pair.cons_touch.mpr
    by_cases hit : Touch p X
    · exact .inr hit
    left
    by_cases bx : b ∈ X
    · exact bx
    have bp := (ok p hp hit).2 b bt bx
    simp [bp] at off
  · intro ok p hp miss
    obtain ⟨b,bt,bp⟩ := cover p hp
    refine ⟨⟨b,bt,fun bx => miss ⟨b,bx,bp⟩⟩, ?_⟩
    intro j jt jx
    by_cases jp : j ∈ p
    · exact jp
    have member : j :: p ∈ residual T A := by
      apply List.mem_flatMap.mpr
      exact ⟨p,hp,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨jt,by simp [jp]⟩,rfl⟩⟩
    exact False.elim ((Pair.cons_touch.mp (ok _ member)).elim jx miss)

private theorem extend (hx : Valid (U.erase a) d S X)
    (ju : j ∈ U) (jx : j ∉ X)
    (other : ∀ p ∈ R, Touch p X)
    (met : ∀ p ∈ A, j = a ∨ j ∈ p ∨ Touch p X) :
    Valid U (d+1) (incident a A ++ R) (j :: X) := by
  refine ⟨List.nodup_cons.mpr ⟨jx,hx.1⟩,
    List.cons_subset.mpr ⟨ju,hx.2.1.trans List.erase_subset⟩, by simp [hx.2.2.1], ?_⟩
  intro q hq
  rcases List.mem_append.mp hq with old | main
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp old
    rcases met p hp with eq | jp | hit
    · exact ⟨j, List.mem_cons_self, List.mem_cons.mpr (.inl eq)⟩
    · exact ⟨j, List.mem_cons_self, .tail _ jp⟩
    · exact Pair.touch_cons.mpr (.inr (Pair.cons_touch.mpr (.inr hit)))
  · exact Pair.touch_cons.mpr (.inr (other q main))

private theorem extend_other (hx : Valid (U.erase a) d S X)
    (ju : j ∈ U) (jx : j ∉ X)
    (other : ∀ p ∈ R, Touch p X) (ok : Protects T A X)
    (choice : j ∈ T ∨ T ⊆ X) :
    Valid U (d+1) (incident a A ++ R) (j :: X) := by
  apply extend hx ju jx other
  intro p hp
  by_cases hit : Touch p X
  · exact .inr (.inr hit)
  obtain ⟨⟨b,bt,bx⟩, forced⟩ := ok p hp hit
  rcases choice with jt | sub
  · exact .inr (.inl (forced j jt jx))
  · exact False.elim (bx (sub bt))

/-- Semantic deletion rule. The reduced pool list S can be chosen freely,
provided each reduced candidate preserves R and satisfies Protects. -/
theorem delete_of (hu : U.Nodup) (au : a ∈ U) (sub : T ⊆ U.erase a)
    (ok : ∀ X, Valid (U.erase a) d S X → (∀ p ∈ R, Touch p X) ∧ Protects T A X)
    (tree : Solve h U (d+1) (incident a A ++ R)) :
    Solve (h-1) (U.erase a) d S := by
  have fresh (X) (hx : Valid (U.erase a) d S X) : a ∉ X :=
    fun m => (hu.mem_erase_iff.mp (hx.2.1 m)).1 rfl
  have out : a ∉ T := fun m => (hu.mem_erase_iff.mp (sub m)).1 rfl
  refine compress tree out (fun X hx => hx.1) fresh ?_ ?_
  · intro X Y j hx hy jx cond
    obtain ⟨other, protection⟩ := ok X hx
    rcases cond with jt | ⟨all, jy⟩
    · exact extend_other hx (List.mem_of_mem_erase (sub jt)) jx other protection (.inl jt)
    · exact extend_other hx (List.mem_of_mem_erase (hy.2.1 jy)) jx other protection (.inr all)
  · intro X hx
    exact extend hx au (fresh X hx) (ok X hx).1 (fun _ _ => .inl rfl)

/-- Delete a centre shared by any number of positive pools. No disjointness
assumptions are made on the residual pools, the transversal or the other
positive pools. A repeated label in T has no effect. -/
theorem delete_star (hu : U.Nodup) (au : a ∈ U) (sub : T ⊆ U.erase a)
    (cover : Transversal T A) (tree : Solve h U (d+1) (incident a A ++ R)) :
    Solve (h-1) (U.erase a) d (residual T A ++ R) := by
  refine delete_of hu au sub ?_ tree
  intro X hx
  exact ⟨fun p hp => hx.2.2.2 p (List.mem_append.mpr (.inr hp)),
    (protects_iff cover).mpr (fun p hp => hx.2.2.2 p (List.mem_append.mpr (.inl hp)))⟩


/-- A feasible reduced problem with a remaining good item forces strictly
positive height in the original problem. This version of the deletion rule
records an actual saved test even at the boundary of the height range. -/
theorem delete_step_of (hu : U.Nodup) (au : a ∈ U) (sub : T ⊆ U.erase a)
    (ok : ∀ X, Valid (U.erase a) d S X → (∀ p ∈ R, Touch p X) ∧ Protects T A X)
    (good : d+1 < U.length) (existsX : ∃ X, Valid (U.erase a) d S X)
    (tree : Solve h U (d+1) (incident a A ++ R)) :
    ∃ k, h = k+1 ∧ Solve k (U.erase a) d S := by
  cases h with
  | succ k => exact ⟨k, rfl, delete_of hu au sub ok tree⟩
  | zero =>
    exfalso
    obtain ⟨X,hx⟩ := existsX
    have diff {V : List Nat} (miss : ¬ V ⊆ X) : ∃ b ∈ V, b ∉ X := by
      apply Classical.byContradiction
      intro none
      apply miss
      intro b bv
      by_cases bx : b ∈ X
      · exact bx
      · exact False.elim (none ⟨b,bv,bx⟩)
    have spare : ∃ j ∈ U.erase a, j ∉ X ∧ (j ∈ T ∨ T ⊆ X) := by
      by_cases all : T ⊆ X
      · have outside : ¬ (U.erase a) ⊆ X := by
          intro small
          have le := (hu.erase a).length_le_of_subset small
          rw [hx.2.2.1,List.length_erase_of_mem au] at le
          omega
        obtain ⟨j,ju,jx⟩ := diff outside
        exact ⟨j,ju,jx,.inr all⟩
      · obtain ⟨j,jt,jx⟩ := diff all
        exact ⟨j,sub jt,jx,.inl jt⟩
    obtain ⟨j,ju,jx,choice⟩ := spare
    have ax : a ∉ X := fun m => (hu.mem_erase_iff.mp (hx.2.1 m)).1 rfl
    obtain ⟨other,protection⟩ := ok X hx
    have l : Valid U (d+1) (incident a A ++ R) (a :: X) :=
      extend hx au ax other (fun _ _ => .inl rfl)
    have r := extend_other hx (List.mem_of_mem_erase ju) jx other protection choice
    have eq := Pair.zero_unique tree l r
    exact (List.mem_cons.mp (eq.subset List.mem_cons_self)).elim
      (fun e => (hu.mem_erase_iff.mp ju).1 e.symm) ax

theorem delete_step (hu : U.Nodup) (au : a ∈ U) (sub : T ⊆ U.erase a)
    (cover : Transversal T A) (good : d+1 < U.length)
    (existsX : ∃ X, Valid (U.erase a) d (residual T A ++ R) X)
    (tree : Solve h U (d+1) (incident a A ++ R)) :
    ∃ k, h = k+1 ∧ Solve k (U.erase a) d (residual T A ++ R) := by
  refine delete_step_of hu au sub ?_ good existsX tree
  intro X hx
  exact ⟨fun p hp => hx.2.2.2 p (List.mem_append.mpr (.inr hp)),
    (protects_iff cover).mpr (fun p hp => hx.2.2.2 p (List.mem_append.mpr (.inl hp)))⟩

/-- The alternative of requiring all pairs in T to be positive. -/
def AtMostOneGood (T X : List Nat) : Prop :=
  ∀ i ∈ T, i ∉ X → ∀ j ∈ T, j ∉ X → i = j

theorem protects_of_clique (cover : Transversal T A) (clique : AtMostOneGood T X) :
    Protects T A X := by
  intro p hp miss
  obtain ⟨b,bt,bp⟩ := cover p hp
  have bx : b ∉ X := fun m => miss ⟨b,m,bp⟩
  exact ⟨⟨b,bt,bx⟩,fun j jt jx => (clique b bt bx j jt jx) ▸ bp⟩

/-- When two labels meet all the affected residual pools, the single
positive pair of these labels is sufficient in the reduced problem. -/
theorem delete_to_pair {c : Nat} (hu : U.Nodup) (au : a ∈ U)
    (sub : [b,c] ⊆ U.erase a) (cover : Transversal [b,c] A)
    (tree : Solve h U (d+1) (incident a A ++ R)) :
    Solve (h-1) (U.erase a) d ([b,c] :: R) := by
  refine delete_of hu au sub ?_ tree
  intro X hx
  refine ⟨fun p hp => hx.2.2.2 p (.tail _ hp), protects_of_clique cover ?_⟩
  have hit := hx.2.2.2 [b,c] List.mem_cons_self
  obtain ⟨x,xm,xp⟩ := hit
  intro i ip ix j jp jx
  simp at ip jp xp
  rcases ip with rfl | rfl <;> rcases jp with rfl | rfl <;>
    first | rfl | exact False.elim (xp.elim (fun m => ix (m ▸ xm)) (fun m => jx (m ▸ xm)))
                 | exact False.elim (xp.elim (fun m => jx (m ▸ xm)) (fun m => ix (m ▸ xm)))

/-- In particular, ab and acz can be replaced by the single pair bc.
The item z and the remaining pools can overlap arbitrarily. -/
theorem pair_triple {c z : Nat} (hu : U.Nodup) (au : a ∈ U)
    (sub : [b,c] ⊆ U.erase a)
    (tree : Solve h U (d+1) ([a,b] :: [a,c,z] :: R)) :
    Solve (h-1) (U.erase a) d ([b,c] :: R) := by
  refine delete_to_pair (A := [[b],[c,z]]) hu au sub ?_ tree
  intro p hp
  simp at hp
  rcases hp with rfl | rfl
  · exact ⟨b, by simp, by simp⟩
  · exact ⟨c, by simp, by simp⟩

/-- A label is safe when it can replace the centre in every candidate
that lacks it, with respect to every affected pool. -/
def Safe (P : List Nat → Prop) (A : List (List Nat)) (b : Nat) : Prop :=
  ∀ X, P X → ∀ p ∈ A, ¬ Touch p X → b ∉ X → b ∈ p

/-- Only a residual pool missed by some candidate needs a safe label. -/
def Criterion (U : List Nat) (P : List Nat → Prop) (A : List (List Nat)) : Prop :=
  ∀ p ∈ A, (∀ X, P X → Touch p X) ∨ ∃ b ∈ U, b ∈ p ∧ Safe P A b

/-- Exact feasibility criterion for Protects with a fixed set of labels.
This characterizes witnesses for this rule, not all possible simulations. -/
theorem protects_criterion :
    (∃ T, T ⊆ U ∧ ∀ X, P X → Protects T A X) ↔ Criterion U P A := by
  classical
  constructor
  · rintro ⟨T,sub,ok⟩ p hp
    by_cases all : ∀ X, P X → Touch p X
    · exact .inl all
    right
    have miss : ∃ X, P X ∧ ¬ Touch p X := by
      apply Classical.byContradiction
      intro no
      apply all
      intro X hx
      exact Classical.byContradiction (fun err => no ⟨X,hx,err⟩)
    obtain ⟨X,hx,off⟩ := miss
    obtain ⟨⟨b,bt,bx⟩,forced⟩ := ok X hx p hp off
    exact ⟨b,sub bt,forced b bt bx,fun Y hy q hq away => (ok Y hy q hq away).2 b bt⟩
  · intro check
    let T := U.filter (fun b => decide (Safe P A b))
    have cut (b) : b ∈ T ↔ b ∈ U ∧ Safe P A b := by simp [T]
    refine ⟨T,fun b bt => ((cut b).mp bt).1, ?_⟩
    intro X hx p hp off
    obtain ⟨b,bu,bp,bs⟩ := (check p hp).resolve_left (fun all => off (all X hx))
    refine ⟨⟨b,(cut b).mpr ⟨bu,bs⟩,fun bx => off ⟨b,bx,bp⟩⟩, ?_⟩
    exact fun j jt => ((cut j).mp jt).2 X hx p hp off

theorem delete_of_criterion (hu : U.Nodup) (au : a ∈ U)
    (keep : ∀ X, Valid (U.erase a) d S X → ∀ p ∈ R, Touch p X)
    (check : Criterion (U.erase a) (Valid (U.erase a) d S) A)
    (tree : Solve h U (d+1) (incident a A ++ R)) :
    Solve (h-1) (U.erase a) d S := by
  obtain ⟨T,sub,ok⟩ := protects_criterion.mpr check
  exact delete_of hu au sub (fun X hx => ⟨keep X hx,ok X hx⟩) tree

/-! ## A criterion computable by pool containment -/

variable {p W : List Nat}

/-- A pool is forced by capacity or by inclusion of a listed pool.
Only labels within the universe contribute to inclusion. -/
def forced (U : List Nat) (d : Nat) (S : List (List Nat)) (p : List Nat) : Bool :=
  decide ((avoid U p).length < d) ||
    S.any (fun r => r.all (fun i => decide (i ∉ U ∨ i ∈ p)))

private theorem forced_spec :
    forced U d S p = true ↔ (avoid U p).length < d ∨
      ∃ r ∈ S, ∀ i ∈ r, i ∉ U ∨ i ∈ p := by
  simp [forced]

private theorem avoid_spec : b ∈ avoid U p ↔ b ∈ U ∧ b ∉ p := by simp [avoid]

theorem forced_sound (ok : forced U d S p = true) (hx : Valid U d S X) :
    Touch p X := by
  rcases forced_spec.mp ok with small | ⟨r,hr,sub⟩
  · apply Classical.byContradiction
    intro miss
    have inc : X ⊆ avoid U p :=
      fun i ix => avoid_spec.mpr ⟨hx.2.1 ix,fun ip => miss ⟨i,ix,ip⟩⟩
    have le := hx.1.length_le_of_subset inc
    exact Nat.not_lt_of_le (hx.2.2.1 ▸ le) small
  · obtain ⟨i,ix,ir⟩ := hx.2.2.2 r hr
    exact ⟨i,ix,(sub i ir).resolve_left (fun bad => bad (hx.2.1 ix))⟩

private theorem choose_hits (can : ∀ r ∈ S, Touch r W) :
    ∃ X, X.Nodup ∧ X ⊆ W ∧ X.length ≤ S.length ∧ ∀ r ∈ S, Touch r X := by
  induction S with
  | nil => exact ⟨[],by simp⟩
  | cons r S ih =>
    obtain ⟨i,iw,ir⟩ := can r List.mem_cons_self
    obtain ⟨X,nx,xw,len,ok⟩ := ih (fun p hp => can p (.tail _ hp))
    by_cases ix : i ∈ X
    · refine ⟨X,nx,xw,Nat.le_succ_of_le len,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact ⟨i,ix,ir⟩
      · exact ok q mem
    · refine ⟨i :: X,List.nodup_cons.mpr ⟨ix,nx⟩,List.cons_subset.mpr ⟨iw,xw⟩,
        Nat.succ_le_succ len,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact ⟨i,List.mem_cons_self,ir⟩
      · exact Pair.touch_cons.mpr (.inr (ok q mem))

private theorem pad_hits {k : Nat} (nw : W.Nodup) (nx : X.Nodup)
    (sub : X ⊆ W) (fit : X.length + k ≤ W.length) :
    ∃ Y, Y.Nodup ∧ X ⊆ Y ∧ Y ⊆ W ∧ Y.length = X.length + k := by
  induction k with
  | zero => exact ⟨X,nx,List.Subset.refl _,sub,rfl⟩
  | succ k ih =>
    obtain ⟨Y,ny,xy,yw,len⟩ := ih (by omega)
    have more : ∃ i ∈ W, i ∉ Y := by
      apply Classical.byContradiction
      intro none
      have wy : W ⊆ Y := by
        intro j jw
        exact Classical.byContradiction (fun jy => none ⟨j,jw,jy⟩)
      have le := nw.length_le_of_subset wy
      omega
    obtain ⟨i,iw,iy⟩ := more
    exact ⟨i :: Y,List.nodup_cons.mpr ⟨iy,ny⟩,fun j jx => .tail _ (xy jx),
      List.cons_subset.mpr ⟨iw,yw⟩,by simp [len,Nat.add_assoc]⟩

/-- With at most d positive pools, capacity and inclusion account for
every forced pool. The converse holds with no bound on the number of pools. -/
theorem forced_iff (hu : U.Nodup) (few : S.length ≤ d) :
    forced U d S p = true ↔ ∀ X, Valid U d S X → Touch p X := by
  refine ⟨fun ok _ hx => forced_sound ok hx, ?_⟩
  intro hit
  apply Classical.byContradiction
  intro bad
  have size : d ≤ (avoid U p).length :=
    Nat.le_of_not_lt (fun lt => bad (forced_spec.mpr (.inl lt)))
  have can : ∀ r ∈ S, Touch r (avoid U p) := by
    intro r hr
    apply Classical.byContradiction
    intro miss
    apply bad
    apply forced_spec.mpr
    refine .inr ⟨r,hr,?_⟩
    intro i ir
    by_cases iu : i ∈ U
    · right
      exact Classical.byContradiction (fun h => miss ⟨i,avoid_spec.mpr ⟨iu,h⟩,ir⟩)
    · exact .inl iu
  obtain ⟨X,nx,xw,len,ok⟩ := choose_hits can
  have nw : (avoid U p).Nodup := hu.filter _
  obtain ⟨Y,ny,xy,yw,sz⟩ := pad_hits (k := d - X.length) nw nx xw (by omega)
  have valid : Valid U d S Y := by
    refine ⟨ny,fun i iy => (avoid_spec.mp (yw iy)).1,by omega,?_⟩
    intro r hr
    obtain ⟨i,ix,ir⟩ := ok r hr
    exact ⟨i,xy ix,ir⟩
  obtain ⟨i,iy,ip⟩ := hit Y valid
  exact (avoid_spec.mp (yw iy)).2 ip

/-- Test a proposed reduced pool list, including preservation of R. -/
def check (U : List Nat) (d : Nat) (S A R : List (List Nat)) : Bool :=
  let safe := U.filter fun b => A.all fun p => decide (b ∈ p) || forced U d S (b :: p)
  R.all (forced U d S) &&
    A.all (fun p => forced U d S p || p.any (fun b => decide (b ∈ safe)))

private theorem check_spec :
    check U d S A R = true ↔
      (∀ r ∈ R, forced U d S r = true) ∧
      (∀ p ∈ A, forced U d S p = true ∨
        ∃ b ∈ p, b ∈ U ∧ ∀ q ∈ A, b ∈ q ∨ forced U d S (b :: q) = true) := by
  simp [check]

theorem check_sound (yes : check U d S A R = true) :
    (∀ X, Valid U d S X → ∀ r ∈ R, Touch r X) ∧ Criterion U (Valid U d S) A := by
  obtain ⟨preserve,rescue⟩ := check_spec.mp yes
  refine ⟨fun _ hx r hr => forced_sound (preserve r hr) hx, ?_⟩
  intro p hp
  rcases rescue p hp with ok | ⟨b,bp,bu,more⟩
  · exact .inl (fun _ hx => forced_sound ok hx)
  refine .inr ⟨b,bu,bp,?_⟩
  intro X hx q hq miss bx
  rcases more q hq with bq | ok
  · exact bq
  · exact False.elim ((Pair.cons_touch.mp (forced_sound ok hx)).elim bx miss)

/-- Deciding existence of a fixed witness by capacity and containment is
exact whenever the proposed reduced pool list has at most d entries. -/
theorem check_iff (hu : U.Nodup) (few : S.length ≤ d) :
    check U d S A R = true ↔
      (∀ X, Valid U d S X → ∀ r ∈ R, Touch r X) ∧
        (∃ T, T ⊆ U ∧ ∀ X, Valid U d S X → Protects T A X) := by
  rw [protects_criterion]
  refine ⟨check_sound, ?_⟩
  rintro ⟨keep,can⟩
  apply check_spec.mpr
  refine ⟨fun r hr => (forced_iff hu few).mpr (fun X hx => keep X hx r hr),?_⟩
  intro p hp
  rcases can p hp with all | ⟨b,bu,bp,safe⟩
  · exact .inl ((forced_iff hu few).mpr all)
  refine .inr ⟨b,bp,bu,?_⟩
  intro q hq
  by_cases bq : b ∈ q
  · exact .inl bq
  right
  apply (forced_iff hu few).mpr
  intro X hx
  apply Pair.cons_touch.mpr
  by_cases hit : Touch q X
  · exact .inr hit
  · exact .inl (Classical.byContradiction (fun bx => bq (safe X hx q hq hit bx)))

/-- The executable check remains sufficient with any number of pools. -/
theorem delete_checked (hu : U.Nodup) (au : a ∈ U)
    (yes : check (U.erase a) d S A R = true)
    (tree : Solve h U (d+1) (incident a A ++ R)) :
    Solve (h-1) (U.erase a) d S :=
  delete_of_criterion hu au (check_sound yes).1 (check_sound yes).2 tree

/- A positive pair suffices after deleting a from a1 and a23. -/
example : check [1,2,3] 1 [[1,2]] [[1],[2,3]] [] = true := by decide

/- Deleting all three star edges for free is unsound in this example. -/
example : check [1,2,3] 1 [] [[1],[2],[3]] [] = false := by decide

/- With more than d pools, the test for a forced pool can be incomplete.
Only [1] satisfies both [1,2] and [1,3] on the one-defective layer. -/
example : forced [1,2,3] 1 [[1,2],[1,3]] [1] = false := by decide

#print axioms forced_iff
#print axioms check_iff
#print axioms delete_checked

#print axioms compress
#print axioms delete_of
#print axioms delete_star
#print axioms delete_step_of
#print axioms delete_step
#print axioms delete_to_pair
#print axioms pair_triple
#print axioms protects_criterion
#print axioms delete_of_criterion

end HHW.Star
