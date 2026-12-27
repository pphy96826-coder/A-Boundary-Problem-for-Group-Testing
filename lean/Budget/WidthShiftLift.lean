import Budget.WidthSparseLift
import Budget.PathSeedBase

/-!
Convert the positive-triple and path masks of the 26-item certificates
to the states used in the uniform induction. Labels need not be consecutive.
-/

namespace HHW.Budget.WidthShift

open WidthSparse
open HHW.Lower (Touch Valid)

variable {w d k b z h i m : Nat} {R : Blocks} {V U X L : List Nat} {P Q : List Nat → Prop}

/-- An embedding with a left inverse on V. Queries are pulled back by
    deleting labels outside the image and mapping the others. -/
private theorem relabel (f g : Nat → Nat) (fg : ∀ i ∈ V, g (f i) = i)
    (t : JointTree w b z h P) (sub : ∀ X, Q X → X ⊆ V ∧ P (X.map f)) : JointTree w b z h Q := by
  have back {X : List Nat} (sx : X ⊆ V) : (X.map f).map g = X := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun i hi => fg i (sx hi))).trans (List.map_id X)
  induction t generalizing Q with
  | leaf one =>
    apply JointTree.leaf
    intro X Y hx hy
    obtain ⟨sx,px⟩ := sub X hx
    obtain ⟨sy,py⟩ := sub Y hy
    have eq := (one _ _ px py).map g
    rwa [back sx, back sy] at eq
  | ask r width cost pos small _ _ no yes =>
    let q := (r.filter fun i => f (g i) == i).map g
    have le : q.length ≤ r.length := by
      unfold q
      rw [List.length_map]
      exact List.length_filter_le ..
    have pull {X : List Nat} (sx : X ⊆ V) : Touch q X ↔ Touch r (X.map f) := by
      constructor
      · rintro ⟨i,ix,iq⟩
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp iq
        obtain ⟨jr,eq⟩ := List.mem_filter.mp hj
        exact ⟨j, List.mem_map.mpr ⟨_,ix,beq_iff_eq.mp eq⟩, jr⟩
      · rintro ⟨j,jx,jr⟩
        obtain ⟨i,ix,rfl⟩ := List.mem_map.mp jx
        have inv := fg i (sx ix)
        exact ⟨i,ix,List.mem_map.mpr ⟨_,List.mem_filter.mpr
          ⟨jr,beq_iff_eq.mpr (congrArg f inv)⟩, inv⟩⟩
    refine .ask q (Nat.le_trans le width) cost pos (small.imp_left (Nat.le_trans le ·)) (no ?_) (yes ?_)
    · rintro X ⟨hx,miss⟩
      have a := sub X hx
      exact ⟨a.1,a.2,mt (pull a.1).mpr miss⟩
    · rintro X ⟨hx,hit⟩
      have a := sub X hx
      exact ⟨a.1,a.2,(pull a.1).mp hit⟩

private theorem injective_map (f g : Nat → Nat) (fg : ∀ i ∈ V, g (f i) = i)
    (nd : X.Nodup) (sub : X ⊆ V) : (X.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  intro i j hi hj ne eq
  have h := congrArg g eq
  rw [fg _ (sub hi), fg _ (sub hj)] at h
  exact ne h

private theorem ordered (f : Nat → Nat) (hx : hits R X)
    (places : ∀ j (lt : j < (deck R).length), f ((deck R)[j]) = i+j) :
    ∀ p ∈ requirements R.length i, Touch p (X.map f) := by
  induction R generalizing i with
  | nil => simp [requirements]
  | cons t R ih =>
    rw [hits] at hx
    intro p hp
    rw [List.length_cons, requirements, List.mem_append, List.mem_singleton] at hp
    rcases hp with inside|rfl
    · apply ih hx.2 _ p inside
      intro j lt
      have eq := places (j+3) (by simp only [deck, List.length_cons]; omega)
      simpa only [deck, List.getElem_cons_succ, show i+(j+3) = i+3+j by omega] using eq
    · have a : f t.a = i := places 0 (by simp [deck])
      have b : f t.b = i+1 := places 1 (by simp [deck])
      have c : f t.c = i+2 := places 2 (by simp [deck])
      rw [three]
      rcases hx.1 with ha|hb|hc
      · exact .inl (List.mem_map.mpr ⟨_,ha,a⟩)
      · exact .inr (.inl (List.mem_map.mpr ⟨_,hb,b⟩))
      · exact .inr (.inr (List.mem_map.mpr ⟨_,hc,c⟩))

def edges (k : Nat) : Nat → List (List Nat)
  | 0 => []
  | m+1 => [if m = 0 then 0 else 3*k+m-1, 3*k+m] :: edges k m

private theorem pathOrder (f : Nat → Nat) (hx : walk R L X) (anchor : f (tip R) = 0)
    (places : ∀ j (lt : j < L.reverse.length), f (L.reverse[j]) = 3*k+j) :
    ∀ p ∈ edges k L.length, Touch p (X.map f) := by
  induction L with
  | nil => simp [edges]
  | cons x L ih =>
    rw [walk] at hx
    rw [List.reverse_cons] at places
    have first := places L.length (by simp)
    rw [List.getElem_concat_length (by simp)] at first
    have rest : ∀ j (lt : j < L.reverse.length), f (L.reverse[j]) = 3*k+j := by
      intro j lt
      have a := places j (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left lt] at a
    have second : f (L.headD (tip R)) = (if L.length = 0 then 0 else 3*k+L.length-1) := by
      cases L with
      | nil => exact anchor
      | cons y L =>
        rw [List.reverse_cons] at rest
        have eq := rest L.length (by simp)
        rw [List.getElem_concat_length (by simp)] at eq
        simp [eq]
    intro p hp
    rw [List.length_cons, edges, List.mem_cons] at hp
    rcases hp with rfl|inRest
    · rw [two]
      rcases hx.1 with here|prev
      · exact .inr (List.mem_map.mpr ⟨_,here,first⟩)
      · exact .inl (List.mem_map.mpr ⟨_,prev,second⟩)
    exact ih hx.2 rest p inRest

private theorem convert (nd : (L ++ deck R ++ U).Nodup) (has : R ≠ [])
    (len : U.length + L.length + 3*R.length = k)
    (t : JointTree w b z h (Valid (List.range k) d
      (edges R.length L.length ++ requirements R.length 0))) :
    JointTree w b z h (state d R L U) := by
  let V := deck R ++ (L.reverse ++ U)
  have mv : (L ++ deck R ++ U).Perm V := by
    unfold V
    rw [← List.append_assoc]
    exact (List.perm_append_comm.trans
      ((List.reverse_perm L).symm.append_left (deck R))).append_right U
  have nv : V.Nodup := mv.nodup_iff.mp nd
  have size : V.length = k := by unfold V; simp only [List.length_append,
      List.length_reverse, deckLength]; omega
  let f (a : Nat) := V.idxOf a
  let g (j : Nat) := V[j]?.getD 0
  have gf : ∀ a ∈ V, g (f a) = a := by
    intro a ha
    have lt := List.idxOf_lt_length_iff.mpr ha
    unfold f g
    rw [List.getElem?_eq_getElem lt]
    exact List.getElem_idxOf lt
  have mark : ∀ j (lt : j < (deck R).length), f ((deck R)[j]) = 0+j := by
    intro j lt
    have bound : j < V.length := by unfold V; rw [List.length_append]; omega
    have eq : V[j] = (deck R)[j] := List.getElem_append_left lt
    rw [← eq, Nat.zero_add]
    exact nv.idxOf_getElem j bound
  have anchor : f (tip R) = 0 := by
    cases R with
    | nil => contradiction
    | cons t R => exact mark 0 (by simp [deck])
  have chain : ∀ j (lt : j < L.reverse.length), f (L.reverse[j]) = 3*R.length+j := by
    intro j lt
    have bound : 3*R.length+j < V.length := by
      rw [List.length_reverse] at lt
      omega
    have eq : V[3*R.length+j] = L.reverse[j] := by
      unfold V
      rw [List.getElem_append_right (by simp), List.getElem_append_left (by rw [List.length_reverse] at lt; simp; omega)]
      simp
    rw [← eq]
    exact nv.idxOf_getElem _ bound
  apply relabel f g gf t
  rintro X ⟨⟨nx,sz,hx,wx⟩,sub⟩
  have sv : X ⊆ V := sub.trans mv.subset
  refine ⟨sv, injective_map f g gf nx sv, ?_, by simp [sz], ?_⟩
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    apply List.mem_range.mpr
    rw [← size]
    exact List.idxOf_lt_length_iff.mpr (sv ha)
  · intro p hp
    exact (List.mem_append.mp hp).elim (pathOrder f wx anchor chain p)
      (ordered f hx mark p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem mask_order (hk : 1 ≤ k) (small : k ≤ 7) (bound : m+2*k < 16) :
    (PathSeed.maskList k m).map (Nine.labels 26) =
      edges k m ++ requirements k 0 := by
  have table : ∀ k : Fin 8, ∀ m : Fin 16, 1 ≤ k.val → m.val+2*k.val < 16 →
      (PathSeed.maskList k.val m.val).map (Nine.labels 26) =
        edges k.val m.val ++ requirements k.val 0 := by decide +kernel
  exact table ⟨k,by omega⟩ ⟨m,by omega⟩ hk bound

/-- Overheads c and p are relative to the number of defectives.
    Only the 56 states strictly before saturation require certificates. -/
def Row (w c p : Nat) : Prop :=
  ∀ {k m : Nat}, 1 ≤ k → k ≤ 7 → m+2*k < 16 →
    JointTree w (8+c-k) (8+p-k) (23-k-m)
      (Valid (List.range 26) 8 ((PathSeed.maskList k m).map (Nine.labels 26)))

theorem seed {c p : Nat} (row : Row w c p) (nd : (L ++ deck R ++ U).Nodup)
    (len : U.length + L.length + 3*R.length = 26) (has : R ≠ [])
    (bound : L.length+2*R.length < 16)
    (height : h+R.length+L.length+1 = 24)
    (total : 8+c ≤ b+R.length) (positive : 8+p ≤ z+R.length) :
    JointTree w b z h (state 8 R L U) := by
  have hk : 1 ≤ R.length := List.length_pos_iff.mpr has
  have s := row hk (by omega) bound
  rw [mask_order hk (by omega) bound, show 23-R.length-L.length = h by omega] at s
  exact convert nd has len (s.weaken (by omega) (by omega))

/-- With no positive blocks, the ordinary shifted-diagonal construction
    works on any list of labels. -/
theorem free (hw : 4 ≤ w) (_nd : U.Nodup) (len : U.length = 3*d+2)
    (hd : 8 ≤ d) (ht : h+1 = 3*d) (tb : 9 ≤ b) (pz : 9 ≤ z) (cap : 5 ≤ w ∨ 10 ≤ b) :
    JointTree w b z h (state d [] [] U) := by
  let f (a : Nat) := U.idxOf a
  let g (j : Nat) := U[j]?.getD 0
  have gf : ∀ a ∈ U, g (f a) = a := by
    intro a ha
    have lt := List.idxOf_lt_length_iff.mpr ha
    unfold f g
    rw [List.getElem?_eq_getElem lt]
    exact List.getElem_idxOf lt
  have both := joint_region (n := U.length) (d := d) (.inr (by omega))
  have t : Joint w b z U.length d h := by
    rcases cap with wide|enough
    · exact JointTree.expand (both.1.lift (by omega : _ ≤ h)) tb pz wide
    · exact JointTree.expand (both.2.lift (by omega : _ ≤ h)) enough pz hw
  apply relabel f g gf t
  rintro X ⟨⟨nx,sz,_,_⟩,sub⟩
  have sv : X ⊆ U := sub
  refine ⟨sv, injective_map f g gf nx sv, ?_, by simp [sz], by simp⟩
  intro j hj
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
  exact List.mem_range.mpr (List.idxOf_lt_length_iff.mpr (sv ha))

end HHW.Budget.WidthShift
