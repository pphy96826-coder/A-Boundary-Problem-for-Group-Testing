import Multi.Models

/-!
Exact simultaneous clique expansion. No closure hypothesis on the
original candidate family is needed. The result also covers different
block sizes at different labels and does not require a common weight.
-/

namespace HHW.Clique.Multi

open Lower

variable {a h : Nat} {U X Y q : List Nat} {w : Nat → Nat}
  {K : Nat → List Nat} {P Q : List Nat → Prop}

private theorem erase_answer (nd : Y.Nodup) :
    Touch q (Y.erase a) ↔ Touch (q.filter (· != a)) Y := by
  constructor
  · rintro ⟨i,im,iq⟩
    obtain ⟨ne,iy⟩ := nd.mem_erase_iff.mp im
    exact ⟨i,iy,List.mem_filter.mpr ⟨iq,bne_iff_ne.mpr ne⟩⟩
  · rintro ⟨i,iy,im⟩
    obtain ⟨iq,ne⟩ := List.mem_filter.mp im
    exact ⟨i,nd.mem_erase_iff.mpr ⟨bne_iff_ne.mp ne,iy⟩,iq⟩

private theorem erase_transfer (a : Nat) (t : Tree h Q)
    (f : ∀ Y, P Y → Y.Nodup ∧ a ∈ Y ∧ Q (Y.erase a)) : Tree h P := by
  refine transfer (fun Y => Y.erase a) t (fun Y py => (f Y py).2.2) ?_ ?_
  · intro Y Z py pz eq
    exact (List.perm_cons_erase (f Y py).2.1).trans
      ((eq.cons a).trans (List.perm_cons_erase (f Z pz).2.1).symm)
  · exact fun q => ⟨q.filter (· != a),fun Y py => erase_answer (f Y py).1⟩

/-- A local payment is implemented by a singleton test of a member a
    of the block. A positive outcome removes a. A negative outcome makes
    all its companions defective, so one of them can stand in for the
    known good member in the smaller problem. -/
theorem Plan.realize (t : Plan U w h P) (l : Layout U K w)
    (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ U) : Tree h (Expanded U K P) := by
  induction t generalizing K with
  | done one forced => exact .leaf (fun _ _ => resolved l one forced)
  | @pay w h P x xu pos _ ih =>
    obtain ⟨a,ax⟩ := l.some_member xu
    obtain ⟨b,bx⟩ := l.second xu ax pos
    have tr := ih (l.shrink xu pos ax) inputs
    refine .ask [a] (erase_transfer b tr ?_) (erase_transfer a tr ?_)
    · rintro Y ⟨⟨X,px,r⟩,miss⟩
      have out : a ∉ Y := fun m => miss ⟨a,m,.head _⟩
      obtain ⟨by',s⟩ := r.drop_good l xu ax bx out
      exact ⟨r.nodup,by',X,px,s⟩
    · rintro Y ⟨⟨X,px,r⟩,i,iy,im⟩
      have ay : a ∈ Y := List.mem_singleton.mp im ▸ iy
      exact ⟨r.nodup,ay,X,px,r.drop_bad l ay⟩
  | ask q free _ _ no yes =>
    refine .ask (physical U K q)
      ((no l (fun X hx => inputs X hx.1)).mono ?_)
      ((yes l (fun X hx => inputs X hx.1)).mono ?_)
    · rintro Y ⟨⟨X,px,r⟩,miss⟩
      exact ⟨X,⟨px,mt (physical_touch l r (inputs X px).2 free).mpr miss⟩,r⟩
    · rintro Y ⟨⟨X,px,r⟩,hit⟩
      exact ⟨X,⟨px,(physical_touch l r (inputs X px).2 free).mp hit⟩,r⟩

private theorem expose (t : Tree (h+1) P) : ∃ q,
    Tree h (fun Y => P Y ∧ ¬ Touch q Y) ∧ Tree h (fun Y => P Y ∧ Touch q Y) := by
  cases t with
  | leaf one =>
    exact ⟨[], .leaf (fun Y Z hy hz => one _ _ hy.1 hz.1),
      .leaf (fun Y Z hy hz => one _ _ hy.1 hz.1)⟩
  | ask q no yes => exact ⟨q,no,yes⟩

/-- For the reverse simulation, when an original query meets any
    nonsingleton block, make a tested member defective and follow the
    positive branch without an ordinary query. This consumes one unit
    of price. Queries on singleton blocks can be carried out directly. -/
theorem plan_of_expanded (l : Layout U K w) (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ U)
    (t : Tree h (Expanded U K P)) : Plan U w h P := by
  induction h generalizing K w P with
  | zero => exact terminal l inputs t
  | succ h ih =>
    obtain ⟨q,no,yes⟩ := expose t
    by_cases free : ∀ i ∈ U, Touch q (K i) → w i = 0
    · refine .ask (labels U K q) (fun i iu m => free i iu (contains_label.mp m).2)
        (ih l (fun X hx => inputs X hx.1) (no.mono ?_))
        (ih l (fun X hx => inputs X hx.1) (yes.mono ?_))
      · rintro Y ⟨X,⟨px,miss⟩,r⟩
        exact ⟨⟨X,px,r⟩,mt (labels_touch l r free).mp miss⟩
      · rintro Y ⟨X,⟨px,hit⟩,r⟩
        exact ⟨⟨X,px,r⟩,(labels_touch l r free).mpr hit⟩
    · simp only [Classical.not_forall] at free
      obtain ⟨x,xu,⟨a,ax,aq⟩,ne⟩ := free
      have pos := Nat.pos_of_ne_zero ne
      refine .pay x xu pos (ih (l.shrink xu pos ax) inputs ?_)
      apply Pair.simulate_a (a := a) yes
      rintro Y ⟨X,px,r⟩
      exact ⟨⟨X,px,r.add l xu ax⟩,Pair.touch_cons.mpr (.inl aq)⟩

/-- A tree for the expanded family has height at most h if and only if
    the compressed problem has a tree whose every path costs at most h.
    Its cost is its ordinary length plus the sum of |K(i)|−1 over all
    original labels i that occur in any test on this path or that are
    good in the identified input. Each such i contributes only once. -/
theorem expansion_iff (l : Layout U K w) (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ U) :
    Tree h (Expanded U K P) ↔ Priced U w h [] P :=
  ⟨fun t => (plan_of_expanded l inputs t).priced l.ground,
   fun t => (t.plan l.ground).realize l inputs⟩

#print axioms Plan.realize
#print axioms plan_of_expanded
#print axioms expansion_iff

end HHW.Clique.Multi
