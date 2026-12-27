import Budget.RainbowFork

/-! # Earlier partners for the representatives of a merged terminal group -/

namespace HHW.ExactPairs.Rainbow

variable {n g u : Nat} {t : Transition n g}

private theorem second_label {H : Labels} (nd : H.Nodup) (many : 2 ≤ H.length) (u : Nat) :
    ∃ v ∈ H, v ≠ u := by
  apply Classical.byContradiction
  intro none
  have few := nd.length_le_of_subset (l₂:=[u])
    (fun i m => List.mem_singleton.mpr (Classical.byContradiction (fun e => none ⟨i,m,e⟩)))
  simp only [List.length_cons,List.length_nil] at few
  omega

/-- Each representative in a merged terminal color has an earlier
    clique partner in the terminal independent set. -/
theorem Trace.mate (w : Trace t) {H : Labels} (h : H ∈ t.B)
    (two : 2 ≤ (meet H w.W).length) {u : Nat} (hu : u ∈ H) (uw : u ∈ w.W) :
    ∃ z ∈ t.A, z ∈ t.C.flatten ∧ z ∈ Graph.neighbours u t.G := by
  have nd := member_nd t.terminal.2.1 h
  obtain ⟨v,vm,vu⟩ := second_label (meet_nd nd _) two u
  obtain ⟨vh,vw⟩ := mem_meet.mp vm
  exact (t.cap H h _ hu (w.earlier uw) _ vh (w.earlier vw)
    vu.symm (w.stable _ uw _ vw)).2

#print axioms Trace.mate

end HHW.ExactPairs.Rainbow
