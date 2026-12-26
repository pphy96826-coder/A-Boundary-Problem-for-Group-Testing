import Single.Growth

namespace HHW.Single
open Lower

variable {s n d h a b : Nat} {U p q : List Nat}

private theorem follow_outside (hu : U.Nodup) (hp : p.Nodup) (sub : p ⊆ U)
    (au : a ∈ U) (bu : b ∈ U) (ne : a ≠ b) (out : a ∉ p)
    (yes : Solve h U (d+1) [[a,b],p]) : H p.length (U.length-1) d ≤ h-1 := by
  have sp : p ⊆ U.erase a := fun i hi =>
    hu.mem_erase_iff.mpr ⟨fun e => out (e ▸ hi),sub hi⟩
  have lower := (H_labels (hu.erase _) hp sp).mpr (delete_pair hu au bu ne yes)
  rwa [List.length_erase_of_mem au] at lower

private theorem follow_pair (hu : U.Nodup) (hp : p.Nodup) (sub : p ⊆ U)
    (au : a ∈ U) (bu : b ∈ U) (ne : a ≠ b) (aq : a ∈ q) (bq : b ∈ q)
    (split : Split h U (d+1) [p] q) : H p.length (U.length-1) d ≤ h-1 := by
  by_cases oa : a ∈ p
  · by_cases ob : b ∈ p
    · have yes : Solve h U (d+1) [[a,b]] := by
        apply weakenSolve (List.Subset.refl _) _ split.2
        intro r hr
        refine ⟨[a,b],List.mem_cons_self,?_⟩
        rcases List.mem_cons.mp hr with rfl | rem
        · simp [List.cons_subset,aq,bq]
        · rw [List.mem_singleton.mp rem]
          simp [List.cons_subset,oa,ob]
      have lower := (M_labels (hu.erase _)).mpr (delete_pair hu au bu ne yes)
      rw [List.length_erase_of_mem au] at lower
      exact Nat.le_trans (H_le_M _ _ _) lower
    · exact follow_outside hu hp sub bu au ne.symm ob
        (split.pos (by simp [List.cons_subset,aq,bq]))
  · exact follow_outside hu hp sub au bu ne oa
      (split.pos (by simp [List.cons_subset,aq,bq]))

private theorem follow_one (hu : U.Nodup) (hp : p.Nodup) (sub : p ⊆ U) (au : a ∈ U)
    (neg : Solve h (avoid U [a]) d [p]) :
    ∃ r, (r = p.length ∨ r+1 = p.length) ∧ H r (U.length-1) d ≤ h := by
  have sp : p.erase a ⊆ avoid U [a] := by
    intro i hi
    obtain ⟨ne,ip⟩ := hp.mem_erase_iff.mp hi
    exact in_avoid.mpr ⟨sub ip,fun m => ne (List.mem_singleton.mp m)⟩
  have sz : (avoid U [a]).length = U.length-1 :=
    avoid_len hu (by simp : [a].Nodup) (List.cons_subset.mpr ⟨au,List.nil_subset _⟩)
  refine ⟨(p.erase a).length,?_,?_⟩
  · by_cases ap : a ∈ p
    · have pos := List.length_pos_of_mem ap
      right
      rw [List.length_erase_of_mem ap]
      omega
    · exact .inl (by rw [List.erase_of_not_mem ap])
  · rw [← sz, H_labels (avoid_nd hu [a]) (hp.erase _) sp]
    apply weakenSolve (List.Subset.refl _) _ neg
    intro r hr
    rw [List.mem_singleton.mp hr]
    exact ⟨_,List.mem_cons_self,List.erase_subset⟩

private theorem first_cases (sn : s ≤ n+1) (short : H s (n+1) (d+1) ≤ h+1) :
    H s n d ≤ h-1 ∨
      ∃ r, (r = s ∨ r+1 = s) ∧ H r n (d+1) ≤ h := by
  obtain ⟨q,sub,t⟩ := first_split (H_le.mp short)
  have sp := List.range_subset.mpr sn
  by_cases pair : ∃ a b, a ∈ q ∧ b ∈ q ∧ a ≠ b
  · obtain ⟨a,b,aq,bq,ne⟩ := pair
    left
    simpa using follow_pair List.nodup_range List.nodup_range sp
      (sub aq) (sub bq) ne aq bq t
  · have single : ∃ a, a ∈ List.range (n+1) ∧ q ⊆ [a] := by
      cases q with
      | nil => exact ⟨0,List.mem_range.mpr (by omega),List.nil_subset _⟩
      | cons a tail =>
        refine ⟨a, sub List.mem_cons_self, ?_⟩
        intro b hb
        exact List.mem_singleton.mpr (Classical.byContradiction
          (fun ne => pair ⟨b,a,hb,List.mem_cons_self,ne⟩))
    obtain ⟨a,au,only⟩ := single
    right
    simpa using follow_one List.nodup_range List.nodup_range sp au (t.neg only)

/-- With at least two defects, a strategy improving on individual testing
    descends one layer with a saving of two tests. -/
theorem short_lift (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d < n)
    (short : H s (n+1) (d+1) < n) :
    H s n d + 2 ≤ H s (n+1) (d+1) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases two : s = 2
    · subst s
      obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨_,(Nat.sub_add_cancel hd).symm⟩
      rw [H_two lt] at short
      rw [H_two lt,H_two (by omega)]
      have := M_lift (by omega : k < n) (by omega)
      omega
    by_cases forced : n+1+1 < s+(d+1)
    · rw [H_auto (by omega) forced] at short ⊢
      have := M_lift lt short
      have := H_le_M s (n+1) d
      omega
    have two_lb : 2 ≤ H s (n+1+1) (d+1) := by
      have lower := H_s_mono (n+1+1) (d+1) hs
      rw [H_two lt] at lower
      have := H_pos (by decide : 2 ≤ 2) hd lt
      have := H_le_M 2 (n+1) d
      omega
    obtain ⟨h,eq⟩ : ∃ h, H s (n+1+1) (d+1) = h+1 := ⟨H s (n+1+1) (d+1)-1,by omega⟩
    rcases first_cases (by omega : s ≤ (n+1)+1) (Nat.le_of_eq eq) with low | rest
    · omega
    obtain ⟨r,sz,cost⟩ := rest
    have hr : 2 ≤ r := by omega
    have dn : d < n := by omega
    have prev := ih hr dn (by omega)
    rcases sz with rfl | eq'
    · have := add_item hr hd dn
      omega
    · subst s
      have := expand hr hd dn
      omega

theorem lift (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d < n) :
    min n (H s n d + 2) ≤ H s (n+1) (d+1) := by
  by_cases short : H s (n+1) (d+1) < n
  · have := short_lift hs hd lt short
    omega
  · omega

theorem lift_one (hs : 3 ≤ s) (hn : 1 ≤ n) :
    min n (H s n 0 + 2) ≤ H s (n+1) 1 := by
  rw [H_zero_bad]
  by_cases small : n = 1
  · subst n
    exact H_pos (by omega) (by decide) (by decide)
  have lower := H_s_mono (n+1) 1 hs
  rw [H_one_bad (by omega)] at lower
  have m : M 3 1 = 2 := M_individual.mpr last_one.2.1
  omega

/-- At least two defective and two nondefective items. -/
theorem individual_succ (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d+1 < n) :
    H s (n+1) (d+1) = n ↔ n ≤ H s n d + 2 := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have lo := lift hs hd (by omega : d < m+1)
  have hi := H_pair_bound (n := m) (s := s) hd
  have := H_upper s m (d+1)
  have := H_upper s (m+1+1) (d+1)
  change H s (m+1+1) (d+1) ≤ max (H s m (d+1)+1) (H s (m+1) d+2) at hi
  omega

/-- Beyond the last optimal size, two additional items cost at most one
    additional test. -/
theorem add_two_items (hs : 2 ≤ s) (hd : 1 ≤ d) (lt : d < n)
    (short : H s n d + 1 < n) : H s (n+2) d ≤ H s n d + 1 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    by_cases one : d = 0
    · subst d
      by_cases sn : s ≤ n
      · rw [H_one_bad sn, H_one_bad (by omega)]
        omega
      · rw [H_auto (by decide : 1 ≤ 1) (by omega : n < s+1)] at short ⊢
        exact Nat.le_trans (H_le_M _ _ _) (M_le_iff.mpr
          (add_two lt short (minimax n 1).1))
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have lift' := short_lift hs (by omega : 1 ≤ d) (by omega : d < m) (by omega)
    have step := ih (by omega) (by omega : d < m) (by omega)
    have pairs := H_pair_bound (s := s) (n := m+1) (by omega : 1 ≤ d)
    change H s (m+1+2) (d+1) ≤ max (H s (m+1) (d+1)+1) (H s (m+2) d+2) at pairs
    omega

#print axioms lift
#print axioms lift_one
#print axioms individual_succ
#print axioms add_two_items

end HHW.Single
