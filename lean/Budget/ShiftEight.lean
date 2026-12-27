import Budget.JointFour
import Budget.SixTriples

/-!
# A simultaneous certificate for (29,8) in 24 tests

Ask six disjoint triples in order. Each negative branch skips precisely
three labels, so the verified continuation for 26 items applies with
the earlier positive tests intact. The all-positive branch is the only
new program required here.
-/

namespace HHW.Budget.Joint

open Lower (Valid Touch)
open Nine (labels candidates)

variable {w b z h : Nat} {P Q : List Nat → Prop} {V : List Nat}

/-- Pull queries back along an injection on the surviving universe. -/
private theorem relabel (f g : Nat → Nat) (fg : ∀ i ∈ V, g (f i) = i)
    (t : JointTree w b z h P) (sub : ∀ X, Q X → X ⊆ V ∧ P (X.map f)) :
    JointTree w b z h Q := by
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
    rwa [back sx,back sy] at eq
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
        exact ⟨j,List.mem_map.mpr ⟨_,ix,beq_iff_eq.mp eq⟩,jr⟩
      · rintro ⟨j,jx,jr⟩
        obtain ⟨i,ix,rfl⟩ := List.mem_map.mp jx
        have inv := fg i (sx ix)
        exact ⟨i,ix,List.mem_map.mpr ⟨_,List.mem_filter.mpr
          ⟨jr,beq_iff_eq.mpr (congrArg f inv)⟩,inv⟩⟩
    refine .ask q (Nat.le_trans le width) cost pos (small.imp_left (Nat.le_trans le ·))
      (no ?_) (yes ?_)
    · rintro X ⟨hx,miss⟩
      have a := sub X hx
      exact ⟨a.1,a.2,mt (pull a.1).mpr miss⟩
    · rintro X ⟨hx,hit⟩
      have a := sub X hx
      exact ⟨a.1,a.2,(pull a.1).mp hit⟩

private def lowerLabel (cut i : Nat) := if i < cut then i else i-3
private def raiseLabel (cut i : Nat) := if i < cut then i else i+3

private def fits (u cut : Nat) (ps : List Nat) : Bool :=
  (labels 29 u).all (fun i => decide (raiseLabel cut (lowerLabel cut i) = i ∧
    lowerLabel cut i ∈ labels 26 67108863)) &&
  ps.all (fun p => (labels 29 p).all (fun i => decide (lowerLabel cut i ∈ labels 26 p)))

private theorem skip {u : Nat} {ps : List Nat} (cut : Nat)
    (ok : fits u cut ps = true) (t : goal 26 67108863 8 h b z w ps) :
    goal 29 u 8 h b z w ps := by
  simp only [fits,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  apply relabel (V := labels 29 u) (lowerLabel cut) (raiseLabel cut)
    (fun i hi => (ok.1 i hi).1) t
  rintro X ⟨nd,sub,len,hits⟩
  refine ⟨sub,?_,?_,by rw [List.length_map,len],?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne eq
    have e := congrArg (raiseLabel cut) eq
    rw [(ok.1 i (sub hi)).1,(ok.1 j (sub hj)).1] at e
    exact ne e
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (ok.1 i (sub hi)).2
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨i,hi,ip⟩ := hits _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    exact ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,ok.2 p hp i ip⟩

set_option maxHeartbeats 5000000

private theorem triple5 : goal 29 536870911 8 19 13 11 8 [28672, 3584, 448, 56, 7] :=
  @splitRule 29 536870911 8 18 13 11 8 [28672, 3584, 448, 56, 7] 229376 (by decide +kernel)
    (skip 15 (by decide +kernel)
      (expand (k' := 12) (z' := 11) (w' := 8) Witness.c88
        (by decide) (by decide) (by decide))) six29

private theorem triple4 : goal 29 536870911 8 20 14 12 8 [3584, 448, 56, 7] :=
  @splitRule 29 536870911 8 19 14 12 8 [3584, 448, 56, 7] 28672 (by decide +kernel)
    (skip 12 (by decide +kernel)
      (expand (k' := 13) (z' := 12) (w' := 8) Witness.c89
        (by decide) (by decide) (by decide))) triple5

private theorem triple3 : goal 29 536870911 8 21 15 13 8 [448, 56, 7] :=
  @splitRule 29 536870911 8 20 15 13 8 [448, 56, 7] 3584 (by decide +kernel)
    (skip 9 (by decide +kernel)
      (expand (k' := 14) (z' := 13) (w' := 8) Witness.c90
        (by decide) (by decide) (by decide))) triple4

private theorem triple2 : goal 29 536870911 8 22 16 14 8 [56, 7] :=
  @splitRule 29 536870911 8 21 16 14 8 [56, 7] 448 (by decide +kernel)
    (skip 6 (by decide +kernel)
      (expand (k' := 15) (z' := 14) (w' := 8) Witness.c91
        (by decide) (by decide) (by decide))) triple3

private theorem triple1 : goal 29 536870911 8 23 17 15 8 [7] :=
  @splitRule 29 536870911 8 22 17 15 8 [7] 56 (by decide +kernel)
    (skip 3 (by decide +kernel)
      (expand (k' := 16) (z' := 15) (w' := 8) Witness.c92
        (by decide) (by decide) (by decide))) triple2

private theorem triple0 : goal 29 536870911 8 24 18 16 8 [] :=
  @splitRule 29 536870911 8 23 18 16 8 [] 7 (by decide +kernel)
    (skip 0 (by decide +kernel)
      (expand (k' := 17) (z' := 16) (w' := 8) Witness.c93
        (by decide) (by decide) (by decide))) triple1

theorem eight29 : Joint 8 18 16 29 8 24 := of_goal triple0

end HHW.Budget.Joint

namespace HHW.Budget

theorem shifted_eight29 : Solvable 18 29 8 24 := Joint.eight29.toCapped.forget

#print axioms Joint.eight29
#print axioms shifted_eight29

end HHW.Budget
