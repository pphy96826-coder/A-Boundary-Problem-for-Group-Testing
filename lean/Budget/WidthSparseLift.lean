import Budget.WidthSparseUpper
import Budget.JointRules

/-!
Relabel a state containing k positive triples consecutively, beginning at
zero, and apply a continuation that uses this fixed numbering.
-/

namespace HHW.Budget.WidthSparse

open HHW.Lower (Touch Valid)

variable {d k b z h i : Nat} {R : Blocks} {V U X : List Nat} {P Q : List Nat → Prop}

/-- An embedding with a left inverse on V. Queries are pulled back by
    deleting labels outside the image and mapping the others. -/
private theorem relabel (f g : Nat → Nat) (fg : ∀ i ∈ V, g (f i) = i)
    (t : JointTree 3 b z h P) (sub : ∀ X, Q X → X ⊆ V ∧ P (X.map f)) : JointTree 3 b z h Q := by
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

def requirements : Nat → Nat → List (List Nat)
  | 0, _ => []
  | k+1, i => requirements k (i+3) ++ [[i,i+1,i+2]]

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

theorem locate (nd : (deck R ++ U).Nodup) (len : (deck R ++ U).length = k)
    (t : JointTree 3 b z h (Valid (List.range k) d (requirements R.length 0))) :
    JointTree 3 b z h (state d R [] U) := by
  let V := deck R ++ U
  let f (a : Nat) := V.idxOf a
  let g (j : Nat) := V[j]?.getD 0
  have gf : ∀ a ∈ V, g (f a) = a := by
    intro a ha
    have lt := List.idxOf_lt_length_iff.mpr ha
    unfold f g
    rw [List.getElem?_eq_getElem lt]
    exact List.getElem_idxOf lt
  apply relabel f g gf t
  rintro X ⟨⟨nx,sz,hx,_⟩,sub⟩
  have sv : X ⊆ V := sub
  refine ⟨sv, injective_map f g gf nx sv, ?_, by simp [sz], ?_⟩
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    apply List.mem_range.mpr
    rw [← len]
    exact List.idxOf_lt_length_iff.mpr (sv ha)
  · apply ordered f hx
    intro j lt
    have bound : j < V.length := by unfold V; rw [List.length_append]; omega
    have eq : V[j] = (deck R)[j] := List.getElem_append_left lt
    rw [← eq, Nat.zero_add]
    exact nd.idxOf_getElem j bound

end HHW.Budget.WidthSparse
