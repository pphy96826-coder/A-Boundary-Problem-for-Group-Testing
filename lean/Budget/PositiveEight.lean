import Budget.JointExact
import Budget.CapLower

/-!
# Finite checks determining the minimum positive charge

Only large tests with a positive response consume the allowance z. The
first-query reduction uses this allowance in its positive child and
retains it in its negative child. The numerical exclusions in this file
are explicit hypotheses. All upper bounds use the checked strategies.
-/

namespace HHW.Budget

variable {n d h w b z a r : Nat}

namespace Joint

/-- The negative side keeps the old positive allowance. The positive
side spends one unit whenever the effective query contains three items. -/
theorem first_positive (hd : d+1 < n+1) (s : Joint w b z (n+1) (d+1) (h+1)) :
    ∃ y q, y ≤ z ∧ (q ≤ 2 ∨ y < z) ∧ Joint w b z (n+1-q) (d+1) h ∧
      (2 ≤ q → ∃ k, h = k+1 ∧ Joint w b y n d k) := by
  cases s with
  | leaf one =>
    obtain ⟨_, hk, _⟩ := compressFull hd (.leaf one : JointTree w b z 0 _)
    omega
  | @ask _ _ c y _ _ p _ charge pos small no yes =>
    let q := (List.range (n+1)).filter (fun i => i ∈ p)
    have sub : q ⊆ List.range (n+1) := (List.filter_sublist ..).subset
    have nd : q.Nodup := List.nodup_range.sublist (List.filter_sublist ..)
    have qp : q ⊆ p := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
    have len := nd.length_le_of_subset qp
    refine ⟨y, q.length, pos, small.imp (Nat.le_trans len ·) And.right, ?_, ?_⟩
    · apply negative sub nd
      apply (no.weaken charge (Nat.le_refl _)).mono
      rintro X ⟨hx, miss⟩
      refine ⟨hx, ?_⟩
      rintro ⟨i, ix, ip⟩
      exact miss ⟨i, ix, List.mem_filter.mpr ⟨hx.2.1 ix, decide_eq_true ip⟩⟩
    · intro big
      apply positive hd sub nd big
      apply (yes.weaken charge (Nat.le_refl _)).mono
      rintro X ⟨hx, i, ix, iq⟩
      exact ⟨hx, i, ix, qp iq⟩

private theorem no_short (hw : 2 ≤ w)
    (no : ¬ Joint w b a (3*r) r (3*r-2))
    (za : z ≤ a) (zr : z < r) (zd : z < d) (dn : d < n)
    (short : h+2 ≤ n) (line : 2*h+4 ≤ n+3*d)
    (s : Joint w b z n d h) : False := by
  induction h using Nat.strongRecOn generalizing z d n with
  | ind h ih =>
    have twice := Budget.twice_bad dn short s.toCapped.forget
    have edge : h+2 = n → r < d := by
      intro eq
      apply Nat.lt_of_not_ge
      intro le
      have diag : Joint w b z (3*d) d (3*d-2) :=
        (s.extend hw dn (by omega) (by omega : n ≤ 3*d)).lift (by omega)
      have later := region (n := 3*r) hw (by omega) diag (.inl le)
      exact no ((later.weaken (Nat.le_refl _) za).lift (by omega))
    cases d with
    | zero => omega
    | succ d =>
      cases n with
      | zero => omega
      | succ n =>
        cases h with
        | zero => omega
        | succ h =>
          obtain ⟨y,q,yz,small,neg,pos⟩ := first_positive dn s
          by_cases takeNo : q ≤ 1 ∨ (q = 2 ∧ h+1+3 ≤ n+1)
          · exact ih h (by omega) za zr (by omega) (by omega) (by omega) (by omega) neg
          obtain ⟨k,cost,yes⟩ := pos (by omega)
          have smaller : y < d := by
            rcases small with cheap | charged
            · have := edge (by omega)
              omega
            · omega
          exact ih k (by omega) (by omega) (by omega) smaller
            (by omega) (by omega) (by omega) yes

/-- Any one impossible diagonal forces the pair height above the
positive allowance. The restrictions on total charge and width are fixed. -/
theorem exact_positive_from_diagonal (hw : 2 ≤ w)
    (no : ¬ Joint w b a (3*r) r (3*r-2))
    (za : z ≤ a) (zr : z < r) (zd : z < d) (dn : d < n) :
    Joint w b z n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h := by
  constructor
  · intro s
    apply Nat.le_of_not_gt
    intro lt
    exact no_short hw no za zr zd dn (by omega) (by omega) s
  · intro enough
    exact JointTree.pair_only hw ((Budget.pair_upper 0 (by omega) dn).lift enough)

end Joint

/-- No restrictions on width or on negative large tests. -/
def PositiveOnly (z n d h : Nat) : Prop :=
  ∃ u : ORTree n, ∀ xs, xs.length = n → xs.count true = d →
    u.eval xs = xs ∧ tests u xs ≤ h ∧ positives 3 u xs ≤ z

theorem Joint.positive_only (s : Joint w b z n d h) : PositiveOnly z n d h := by
  obtain ⟨u,_,ok⟩ := Joint.iff_exists_tree.mp s
  exact ⟨u,fun xs hn hx => (ok xs hn hx).imp_right (fun a => a.imp_right And.right)⟩

theorem PositiveOnly.joint (s : PositiveOnly z n d h) :
    ∃ w, 2 ≤ w ∧ Joint w h z n d h := by
  obtain ⟨u,ok⟩ := s
  refine ⟨Joint.width u + 2, by omega, Joint.iff_exists_tree.mpr ⟨u,by omega,?_⟩⟩
  intro xs hn hx
  obtain ⟨eq,ht,charge⟩ := ok xs hn hx
  exact ⟨eq,ht,Nat.le_trans (large_le_tests u xs) ht,charge⟩

theorem positive_eight_of_check (check : ¬ PositiveOnly 8 26 8 23)
    (small : z ≤ 8) (zd : z < d) (dn : d < n) :
    PositiveOnly z n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h := by
  constructor
  · intro s
    obtain ⟨w,hw,t⟩ := s.joint
    have no : ¬ Joint w h 8 27 9 25 := by
      intro yes
      obtain ⟨k,eq,sub⟩ := Joint.shortStep hw (by decide : 9 < 27) (by decide : 25 < 26) yes
      exact check (sub.lift (by omega)).positive_only
    exact (Joint.exact_positive_from_diagonal (r := 9) hw no small (by omega) zd dn).mp t
  · intro le
    have t : Joint 2 0 z n d h :=
      JointTree.pair_only (by decide) ((Budget.pair_upper 0 (by omega) dn).lift le)
    exact t.positive_only

/-- On even-good instances in the linear region the least number of
positive charges needed to beat pairs is nine, given the finite check. -/
theorem least_positive_even_of_check (check : ¬ PositiveOnly 8 26 8 23)
    (hd : 9 ≤ d) (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    PositiveOnly z n d ((n+3*d)/2-2) ↔ 9 ≤ z := by
  constructor
  · intro s
    apply Nat.le_of_not_gt
    intro small
    have le := (positive_eight_of_check check (by omega : z ≤ 8) (by omega)
      (by omega : d < n)).mp s
    omega
  · intro pos
    have s : Joint 4 10 z n d ((n+3*d)/2-2) :=
      (Joint.upper (.inl hd) (.inr ⟨by decide,by decide⟩) pos).lift (by omega)
    exact s.positive_only

theorem least_positive_diagonal_of_check (check : ¬ PositiveOnly 8 26 8 23)
    (hd : 9 ≤ d) :
    PositiveOnly z (3*d) d (3*d-2) ↔ 9 ≤ z := by
  have eq := least_positive_even_of_check (z := z) check hd (Nat.le_refl _) (by omega)
  rwa [show (3*d+3*d)/2-2 = 3*d-2 by omega] at eq

/-- Where n−d is even, both numerical checks give the exact simultaneous
criterion at widths at least four and at least ten defects. -/
theorem joint_even_of_checks (positive : ¬ PositiveOnly 8 26 8 23)
    (narrow : ¬ Capped 4 9 29 9 26) (hw : 4 ≤ w) (hd : 10 ≤ d)
    (region : 3*d ≤ n) (even : (n-d)%2 = 0) :
    Joint w b z n d ((n+3*d)/2-2) ↔ 9 ≤ z ∧ (5 ≤ w ∧ 9 ≤ b ∨ 4 ≤ w ∧ 10 ≤ b) := by
  constructor
  · intro s
    have both := (least_positive_even_of_check positive (by omega) region even).mp
      s.limit.positive_only
    by_cases wide : 5 ≤ w
    · omega
    have eq : w = 4 := by omega
    subst w
    by_cases small : b ≤ 9
    · have le := (four_pair_of_check narrow small (by omega)
        (by omega : d < n)).mp s.toCapped
      omega
    · omega
  · rintro ⟨pos,row⟩
    exact (Joint.upper (.inl (by omega)) row pos).lift (by omega)

/-- On the diagonal the criterion extends down to nine defects. -/
theorem joint_diagonal_of_checks (positive : ¬ PositiveOnly 8 26 8 23)
    (narrow : ¬ Capped 4 9 29 9 26) (hw : 4 ≤ w) (hd : 9 ≤ d) :
    Joint w b z (3*d) d (3*d-2) ↔ 9 ≤ z ∧ (5 ≤ w ∧ 9 ≤ b ∨ 4 ≤ w ∧ 10 ≤ b) := by
  constructor
  · intro s
    have both := (least_positive_diagonal_of_check positive hd).mp s.limit.positive_only
    by_cases wide : 5 ≤ w
    · omega
    have eq : w = 4 := by omega
    subst w
    have ten := (four_diagonal_of_check narrow hd).mp s.toCapped
    omega
  · rintro ⟨pos,row⟩
    exact (Joint.upper (.inl hd) row pos).lift (by omega)

/-- A leading pair transports the criterion to the next even size at fixed d. -/
theorem joint_shifted_of_checks (positive : ¬ PositiveOnly 8 26 8 23)
    (narrow : ¬ Capped 4 9 29 9 26) (hw : 4 ≤ w) (hd : 8 ≤ d) :
    Joint w b z (3*d+2) d (3*d-1) ↔ 9 ≤ z ∧ (5 ≤ w ∧ 9 ≤ b ∨ 4 ≤ w ∧ 10 ≤ b) := by
  constructor
  · intro s
    apply (joint_diagonal_of_checks positive narrow hw (by omega : 9 ≤ d+1)).mp
    rw [show 3*(d+1) = 3*d+3 by omega]
    have no : Joint w b z (3*d+1) (d+1) (3*d-1+1) :=
      (Joint.individual (by omega)).lift (by omega)
    exact (Joint.pair (by omega) no s).lift (by omega)
  · rintro ⟨pos,row⟩
    exact (Joint.upper (.inr (by omega)) row pos).lift (by omega)

#print axioms joint_even_of_checks
#print axioms joint_diagonal_of_checks
#print axioms joint_shifted_of_checks
#print axioms Joint.exact_positive_from_diagonal
#print axioms positive_eight_of_check
#print axioms least_positive_even_of_check
#print axioms least_positive_diagonal_of_check

end HHW.Budget
