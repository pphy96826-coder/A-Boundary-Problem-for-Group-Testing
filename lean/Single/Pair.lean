import Single.Core

/-! A positive pair can be contracted even if its surviving member
    occurs in other pools. Only the reverse construction needs both
    labels to be absent from the other pools. -/
namespace HHW.Single
open Lower

variable {a b d h : Nat} {U V X Y q : List Nat} {R : List (List Nat)}
  {P Q : List Nat → Prop}

/-- As long as neither member of the pair has been tested, these
    alternative configurations are still compatible with the history. -/
private def Extra (b : Nat) (P Q : List Nat → Prop) : Prop :=
  ∀ X Y j, P X → P Y → b ∈ X → j ∈ Y → j ∉ X → Q (j :: X)

private theorem final_subset (hab : a ≠ b) (aq : a ∉ q) (bq : b ∉ q)
    (no : Tree 0 (fun X => Q X ∧ ¬ Touch q X))
    (yes : Tree 0 (fun X => Q X ∧ Touch q X))
    (fresh : ∀ X, P X → a ∉ X) (extra : Extra b P Q)
    (left : ∀ X, P X → Q (a :: X))
    (right : ∀ X, P X → Q (Pair.turn a b X))
    (hx : P X) (hy : P Y) : Y ⊆ X := by
  have bx := Pair.last_query hab aq bq (fresh X hx) no yes (left X hx) (right X hx)
  intro j jy
  apply Classical.byContradiction
  intro miss
  have third := extra X Y j hx hy bx jy miss
  have absent : a ∉ j :: X := by
    intro m
    rcases List.mem_cons.mp m with eq | ax
    · exact fresh Y hy (eq ▸ jy)
    · exact fresh X hx ax
  by_cases jq : j ∈ q
  · have eq := Pair.zero_unique yes ⟨left Y hy, Pair.touch_cons.mpr (.inr ⟨j,jy,jq⟩)⟩
      ⟨third, Pair.touch_cons.mpr (.inl jq)⟩
    exact absent (eq.subset List.mem_cons_self)
  by_cases t : Touch q X
  · have eq := Pair.zero_unique yes ⟨left X hx, Pair.touch_cons.mpr (.inr t)⟩
      ⟨third, Pair.touch_cons.mpr (.inr t)⟩
    exact absent (eq.subset List.mem_cons_self)
  · have eq := Pair.zero_unique no ⟨left X hx, by simp [Pair.touch_cons,aq,t]⟩
      ⟨third, by simp [Pair.touch_cons,jq,t]⟩
    exact absent (eq.subset List.mem_cons_self)

private theorem compress (hab : a ≠ b) (t : Tree h Q)
    (nd : ∀ X, P X → X.Nodup) (fresh : ∀ X, P X → a ∉ X)
    (extra : Extra b P Q) (left : ∀ X, P X → Q (a :: X))
    (right : ∀ X, P X → Q (Pair.turn a b X)) : Tree (h-1) P := by
  induction t generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => (one _ _ (left X hx) (left Y hy)).cons_inv)
  | @ask k Q q no yes ihno ihyes =>
    by_cases aq : a ∈ q
    · exact Pair.simulate_a (a := a) yes
        (fun X hx => ⟨left X hx, Pair.touch_cons.mpr (.inl aq)⟩)
    by_cases bq : b ∈ q
    · exact Pair.simulate_b yes hab fresh (fun X hx => ⟨right X hx, Pair.turn_hit bq⟩)
    cases k with
    | zero =>
      apply Tree.leaf
      intro X Y hx hy
      apply (List.perm_ext_iff_of_nodup (nd _ hx) (nd _ hy)).mpr
      exact fun _ => ⟨fun m => final_subset hab aq bq no yes fresh extra left right hy hx m,
        fun m => final_subset hab aq bq no yes fresh extra left right hx hy m⟩
    | succ k =>
      refine .ask q ?_ ?_
      · refine ihno (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1) ?_
          (fun X hx => ⟨left X hx.1, fun hit => (Pair.touch_cons.mp hit).elim aq hx.2⟩)
          (fun X hx => ⟨right X hx.1, mt (Pair.turn_outside aq bq).mp hx.2⟩)
        intro X Y j hx hy bx jy jx
        exact ⟨extra X Y j hx.1 hy.1 bx jy jx,
          fun hit => (Pair.touch_cons.mp hit).elim (fun jq => hy.2 ⟨j,jy,jq⟩) hx.2⟩
      · refine ihyes (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1) ?_
          (fun X hx => ⟨left X hx.1, Pair.touch_cons.mpr (.inr hx.2)⟩)
          (fun X hx => ⟨right X hx.1, (Pair.turn_outside aq bq).mpr hx.2⟩)
        intro X Y j hx hy bx jy jx
        exact ⟨extra X Y j hx.1 hy.1 bx jy jx, Pair.touch_cons.mpr (.inr hx.2)⟩

/-- No disjointness assumption on b and the old positive pools. -/
theorem delete_pair (hu : U.Nodup) (au : a ∈ U) (bu : b ∈ U) (hab : a ≠ b)
    (tree : Solve h U (d+1) ([a,b] :: R)) : Solve (h-1) (U.erase a) d R := by
  have fresh (X) (hx : Valid (U.erase a) d R X) : a ∉ X :=
    fun m => (hu.mem_erase_iff.mp (hx.2.1 m)).1 rfl
  have left (X) (hx : Valid (U.erase a) d R X) :
      Valid U (d+1) ([a,b] :: R) (a :: X) :=
    Pair.cons_valid hx (fresh X hx) List.erase_subset au List.mem_cons_self
  refine compress hab tree (fun _ hx => hx.1) fresh ?_ left ?_
  · intro X Y j hx hy bx jy jx
    refine ⟨List.nodup_cons.mpr ⟨jx,hx.1⟩,
      List.cons_subset.mpr ⟨List.mem_of_mem_erase (hy.2.1 jy), hx.2.1.trans List.erase_subset⟩,
      by simp [hx.2.2.1], ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨b,.tail _ bx,.tail _ List.mem_cons_self⟩
    · exact Pair.touch_cons.mpr (.inr (hx.2.2.2 p hp))
  · intro X hx
    by_cases bx : b ∈ X
    · simpa [Pair.turn,bx] using left X hx
    · simp only [Pair.turn,if_neg bx]
      exact Pair.cons_valid hx bx List.erase_subset bu (.tail _ List.mem_cons_self)

private theorem erase_touch (nd : X.Nodup) (a : Nat) (q : List Nat) :
    Touch (q.filter (· != a)) X ↔ Touch q (X.erase a) := by
  constructor
  · rintro ⟨i, hi, hq⟩
    obtain ⟨iq, ne⟩ := List.mem_filter.mp hq
    exact ⟨i, nd.mem_erase_iff.mpr ⟨bne_iff_ne.mp ne, hi⟩, iq⟩
  · rintro ⟨i, hi, iq⟩
    obtain ⟨ne, ix⟩ := nd.mem_erase_iff.mp hi
    exact ⟨i, ix, List.mem_filter.mpr ⟨iq, bne_iff_ne.mpr ne⟩⟩

theorem restore (t : Tree h P) (ok : ∀ X, Q X → X.Nodup ∧ a ∈ X ∧ P (X.erase a)) :
    Tree h Q := by
  induction t generalizing Q with
  | leaf one =>
    apply Tree.leaf
    intro X Y hx hy
    obtain ⟨_, ax, px⟩ := ok X hx
    obtain ⟨_, ay, py⟩ := ok Y hy
    exact (List.perm_cons_erase ax).trans
      (((one _ _ px py).cons a).trans (List.perm_cons_erase ay).symm)
  | ask q _ _ no yes =>
    apply Tree.ask (q.filter (· != a))
    · apply no
      rintro X ⟨hx, miss⟩
      obtain ⟨nd, ax, px⟩ := ok X hx
      exact ⟨nd, ax, px, mt (erase_touch nd a q).mpr miss⟩
    · apply yes
      rintro X ⟨hx, hit⟩
      obtain ⟨nd, ax, px⟩ := ok X hx
      exact ⟨nd, ax, px, (erase_touch nd a q).mp hit⟩

theorem erase_valid (hx : Valid U (d+1) R X) (ax : a ∈ X) (sub : X.erase a ⊆ V)
    (out : ∀ p ∈ R, a ∉ p) : Valid V d R (X.erase a) := by
  refine ⟨hx.1.erase _,sub,by rw [List.length_erase_of_mem ax, hx.2.2.1, Nat.add_sub_cancel],?_⟩
  intro p hp
  obtain ⟨i,hi,ip⟩ := hx.2.2.2 p hp
  exact ⟨i,hx.1.mem_erase_iff.mpr ⟨fun e => out p hp (e ▸ ip),hi⟩,ip⟩

theorem use_pair (hu : U.Nodup) (oa : ∀ p ∈ R, a ∉ p) (ob : ∀ p ∈ R, b ∉ p)
    (tree : Solve h (U.erase a) d R) : Solve (h+1) U (d+1) ([a,b] :: R) := by
  have old (X) (hx : Valid U (d+1) ([a,b] :: R) X) : Valid U (d+1) R X :=
    ⟨hx.1,hx.2.1,hx.2.2.1,fun p hp => hx.2.2.2 p (.tail _ hp)⟩
  apply Tree.ask [a]
  · apply restore (a := b) tree
    rintro X ⟨hx,miss⟩
    have absent : a ∉ X := fun m => miss ⟨a,m,List.mem_cons_self⟩
    have bx : b ∈ X := by
      obtain ⟨i,hi,ip⟩ := hx.2.2.2 [a,b] List.mem_cons_self
      rcases List.mem_cons.mp ip with rfl | ib
      · exact False.elim (absent hi)
      · exact List.mem_singleton.mp ib ▸ hi
    refine ⟨hx.1,bx,erase_valid (old _ hx) bx ?_ ob⟩
    intro i hi
    have ix := List.mem_of_mem_erase hi
    exact hu.mem_erase_iff.mpr ⟨fun e => absent (e ▸ ix),hx.2.1 ix⟩
  · apply restore (a := a) tree
    rintro X ⟨hx,i,hi,ip⟩
    have ax : a ∈ X := List.mem_singleton.mp ip ▸ hi
    refine ⟨hx.1,ax,erase_valid (old _ hx) ax ?_ oa⟩
    intro j hj
    obtain ⟨ne,jx⟩ := hx.1.mem_erase_iff.mp hj
    exact hu.mem_erase_iff.mpr ⟨ne,hx.2.1 jx⟩

theorem H_two {n : Nat} (lt : d < n) : H 2 (n+1) (d+1) = M n d + 1 := by
  have au : 0 ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  have bu : 1 ∈ List.range (n+1) := List.mem_range.mpr (by omega)
  have nd := List.nodup_range (n := n+1)
  have sub (k : Nat) : M n d ≤ k ↔ Solve k ((List.range (n+1)).erase 0) d [] := by
    rw [← M_labels (nd.erase 0), List.length_erase_of_mem au, List.length_range, Nat.add_sub_cancel]
  apply Nat.le_antisymm
  · apply H_le.mpr
    exact use_pair (a := 0) (b := 1) nd (by simp) (by simp) ((sub _).mp (Nat.le_refl _))
  · have t : Solve (H 2 (n+1) (d+1)) (List.range (n+1)) (d+1) [[0,1]] :=
      H_spec 2 (n+1) (d+1)
    have lower := (sub _).mpr (delete_pair nd au bu (by decide) t)
    have := H_pos (by decide : 2 ≤ 2) (by omega : 1 ≤ d+1) (by omega : d+1 < n+1)
    omega

#print axioms delete_pair
#print axioms H_two

end HHW.Single
