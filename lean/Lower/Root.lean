import Lower.Base
import Lower.Count
import Lower.Rename

namespace HHW.Lower

variable {U lo hi q : List Nat} {R : List (List Nat)} {d h : Nat}

/-- Restrict an arbitrary query to the current universe. Both subtrees
    then solve the corresponding states. A leaf also admits a redundant split. -/
theorem first_split (t : Solve (h+1) U d R) : ∃ q, q ⊆ U ∧ Split h U d R q := by
  cases t with
  | leaf one =>
    refine ⟨[], List.nil_subset U, ?_, ?_⟩
    · exact weakenSolve (U := U) (fun _ ha => (List.mem_filter.mp ha).1) (fun p hp => ⟨p, hp, List.Subset.refl p⟩)
        (.leaf one)
    · refine Tree.leaf ?_
      rintro X _ hx _
      obtain ⟨a, _, ha⟩ := hx.2.2.2 [] (List.mem_cons_self ..)
      contradiction
  | ask p no yes =>
    let q := p.filter (fun a => a ∈ U)
    have sub : q ⊆ U := fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
    refine ⟨q, sub, no.mono ?_, yes.mono ?_⟩
    · intro X hx
      have hsub : X ⊆ U := fun _ ha => (List.mem_filter.mp (hx.2.1 ha)).1
      refine ⟨⟨hx.1, hsub, hx.2.2⟩, ?_⟩
      rintro ⟨a, hax, hap⟩
      exact of_decide_eq_true (List.mem_filter.mp (hx.2.1 hax)).2
        (List.mem_filter.mpr ⟨hap, decide_eq_true (hsub hax)⟩)
    · intro X hx
      obtain ⟨a, hax, haq⟩ := hx.2.2.2 q (List.mem_cons_self ..)
      exact ⟨⟨hx.1, hx.2.1, hx.2.2.1, fun r hr => hx.2.2.2 r (.tail _ hr)⟩,
        a, hax, (List.mem_filter.mp haq).1⟩

theorem Split.neg (s : Split h U d R q) (hi' : q ⊆ hi) : Solve h (avoid U hi) d R := by
  refine weakenSolve ?_ (fun p hp => ⟨p, hp, List.Subset.refl p⟩) s.1
  intro a ha
  obtain ⟨hu, notIn⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨hu, decide_eq_true (fun hq => of_decide_eq_true notIn (hi' hq))⟩

theorem Split.pos (s : Split h U d R q) (lo' : lo ⊆ q) : Solve h U d (lo :: R) := by
  refine weakenSolve (List.Subset.refl U) ?_ s.2
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hr
  · exact ⟨lo, .head _, lo'⟩
  · exact ⟨p, .tail _ hr, List.Subset.refl p⟩

end HHW.Lower
