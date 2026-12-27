import Budget.PositiveEight

/-!
# One determining boundary for three simultaneous restrictions

Write m for the smaller of the total and positive large-test allowances.
When the defect count exceeds m, the whole height function is determined
by the first strict saving at count m+1. The width and the total allowance
can also be truncated uniformly, including in the positive-only model.
-/

namespace HHW.Budget

variable {w b z a r c k j m n d h : Nat}

namespace Joint

/-- Last point of individual optimality at a fixed defect count. -/
def Last (w b z k j : Nat) : Prop :=
  j < k ∧ ¬ Joint w b z k j (k-2) ∧ Joint w b z (k+1) j (k-1)

/-- A finite region in which individual testing cannot be beaten. -/
def Zone (w b z r c : Nat) : Prop :=
  ∀ {n d : Nat}, 1 ≤ d → d ≤ r → d < n → n+c ≤ 3*d → ¬ Joint w b z n d (n-2)

theorem Last.positive (s : Last w b z k j) : 1 ≤ j := by
  cases j with
  | zero => exact False.elim (s.2.1 emptyBad)
  | succ j => omega

theorem Last.iff (s : Last w b z k j) (hw : 2 ≤ w) (dn : j < n) :
    ¬ Joint w b z n j (n-2) ↔ n ≤ k := by
  have hd := s.positive
  have jk := s.1
  constructor
  · intro no
    apply Nat.le_of_not_gt
    intro lt
    exact no ((s.2.2.extend hw (by omega) (by omega) lt).lift (by omega))
  · exact fun le t => s.2.1 ((t.extend hw dn (by omega) le).lift (by omega))

theorem Last.unique (s : Last w b z k j) (t : Last w b z m j) (hw : 2 ≤ w) : k = m :=
  Nat.le_antisymm ((t.iff hw s.1).mp s.2.1) ((s.iff hw t.1).mp t.2.1)

theorem Last.bounds (s : Last w b z k j) (hw : 2 ≤ w) : 2*j+1 ≤ k ∧ k ≤ 3*j := by
  have hd := s.positive
  have jk := s.1
  have lo := twice_bad (by omega : j < k+1) (by omega : k-1+2 ≤ k+1)
    s.2.2.toCapped.forget
  refine ⟨by omega, ?_⟩
  apply Nat.le_of_not_gt
  intro lt
  exact s.2.1 (JointTree.pair_only hw ((pair_upper 0 hd jk).lift (by omega)))

private theorem exists_before (hd : 1 ≤ d) (dn : d < n) (s : Joint w b z n d (n-2)) :
    ∃ k, Last w b z k d := by
  induction n with
  | zero => omega
  | succ n ih =>
    have smaller : d < n := by
      have := twice_bad dn (by omega) s.toCapped.forget
      omega
    by_cases prev : Joint w b z n d (n-2)
    · exact ih smaller prev
    · exact ⟨n, smaller, prev, s.lift (by omega)⟩

theorem exists_last (w b z d : Nat) (hw : 2 ≤ w) (hd : 1 ≤ d) :
    ∃ k, Last w b z k d := by
  apply exists_before hd (by omega : d < 3*d+1)
  exact JointTree.pair_only hw ((pair_upper 0 hd (by omega : d < 3*d+1)).lift (by omega))

theorem Last.zone (s : Last w b z k r) (hw : 2 ≤ w) : Zone w b z r (3*r-k) := by
  intro n d hd dr dn near t
  have twice := twice_bad dn (by omega) t.toCapped.forget
  have first : Joint w b z (n-1+1) d (n-1-1) := by
    rw [show n-1+1 = n by omega]
    exact t
  have later := propagate hw hd (by omega) first (r-d)
  rw [show d+(r-d) = r by omega] at later
  have rk := s.1
  exact s.2.1 ((later.extend hw (by omega) (by omega) (n := k) (by omega)).lift (by omega))

/-- A known boundary gives an upper bound at all later defect counts. -/
theorem Last.upper (s : Last w b z k j) (hw : 2 ≤ w) (le : j ≤ d) :
    Joint w b z n d (min (n-1) ((n+3*d-(3*j-k))/2-1)) := by
  have hd := s.positive
  have jk := s.1
  have bd := s.bounds hw
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  by_cases small : n ≤ k+3*u
  · rw [Nat.min_eq_left (by omega)]
    exact individual hw
  have next := propagate hw hd jk s.2.2 u
  exact (next.extend hw (by omega) (by omega) (n := n) (by omega)).lift (by omega)

/-- When the height is exactly two below the population the finite
region excludes an uncharged pair step at a low defect count. At a
large query the positive branch spends a unit of the positive budget. -/
theorem Zone.no_short (zone : Zone w b z r c) (az : a ≤ z) (ar : a < r) (ad : a < d)
    (dn : d < n) (short : h+2 ≤ n) (line : 2*h+c+4 ≤ n+3*d)
    (s : Joint w b a n d h) : False := by
  induction h using Nat.strongRecOn generalizing a d n with
  | ind h ih =>
    have twice := Budget.twice_bad dn short s.toCapped.forget
    have edge : h+2 = n → r < d := by
      intro eq
      apply Nat.lt_of_not_ge
      intro le
      exact zone (by omega) le dn (by omega)
        ((s.weaken (Nat.le_refl _) az).lift (by omega))
    cases d with
    | zero => omega
    | succ d =>
      cases n with
      | zero => omega
      | succ n =>
        cases h with
        | zero => omega
        | succ h =>
          obtain ⟨y,q,ya,small,neg,pos⟩ := first_positive dn s
          by_cases takeNo : q ≤ 1 ∨ (q = 2 ∧ h+1+3 ≤ n+1)
          · exact ih h (by omega) az ar (by omega) (by omega) (by omega) (by omega) neg
          obtain ⟨u,cost,yes⟩ := pos (by omega)
          have smaller : y < d := by
            rcases small with cheap | charged
            · have := edge (by omega)
              omega
            · omega
          exact ih u (by omega) (by omega) (by omega) smaller
            (by omega) (by omega) (by omega) yes

theorem Zone.lower (zone : Zone w b z r c) (az : a ≤ z) (ar : a < r) (ad : a < d)
    (dn : d < n) (s : Joint w b a n d h) :
    min (n-1) ((n+3*d-c)/2-1) ≤ h := by
  apply Nat.le_of_not_gt
  intro lt
  exact zone.no_short az ar ad dn (by omega) (by omega) s

theorem Last.exact_iff (s : Last w b z k (min b z+1)) (hw : 2 ≤ w)
    (less : min b z < d) (dn : d < n) :
    Joint w b z n d h ↔ min (n-1) ((n+3*d-(3*(min b z+1)-k))/2-1) ≤ h :=
  ⟨fun t => Zone.lower (s.zone hw) (Nat.min_le_right _ _) (Nat.lt_succ_self _) less dn t.limit,
   (s.upper hw less).lift⟩

theorem Last.stable (s : Last w b z k (min b z+1)) (t : Last w b z n d)
    (hw : 2 ≤ w) (less : min b z < d) : 3*d-n = 3*(min b z+1)-k := by
  have bd := s.bounds hw
  have tn := t.1
  have lo := (s.exact_iff hw less (Nat.lt_succ_of_lt tn)).mp t.2.2
  have hi := mt (s.exact_iff hw less tn).mpr t.2.1
  omega

/-- A single integer determines every exact height beyond the smaller of
the two allowances, with the width restriction retained throughout. -/
theorem exact_formula (w b z : Nat) (hw : 2 ≤ w) :
    ∃ k, Last w b z k (min b z+1) ∧
      (∀ {n d h : Nat}, min b z < d → d < n →
        (Joint w b z n d h ↔ min (n-1) ((n+3*d-(3*(min b z+1)-k))/2-1) ≤ h)) ∧
      (∀ {n d : Nat}, min b z < d → Last w b z n d → 3*d-n = 3*(min b z+1)-k) := by
  obtain ⟨k,s⟩ := exists_last w b z (min b z+1) hw (by omega)
  exact ⟨k,s,fun less dn => s.exact_iff hw less dn, fun less t => s.stable t hw less⟩

private theorem avoid_bound {q xs : List Bool} (len : q.length = xs.length)
    (miss : poolOr q xs = false) : q.count true + xs.count true ≤ xs.length := by
  induction q generalizing xs with
  | nil => simp only [List.length_nil, eq_comm (a := 0), List.length_eq_zero_iff] at len
           subst xs
           decide
  | cons i q ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have same := Nat.succ.inj len
      have sub : poolOr q xs = false := (Bool.or_eq_false_iff.mp miss).2
      have bound := ih same sub
      cases i <;> cases x <;> simp [poolOr] at miss ⊢ <;> omega

/-- Every pool in a pruned tree is disjoint from some legal defective set. -/
theorem width_le_good {Q : List Bool → Prop} {u : ORTree n} (pruned : u.Pruned Q)
    (valid : ∀ xs, Q xs → xs.length = n ∧ xs.count true = d) :
    width u ≤ n-d := by
  induction u generalizing Q with
  | leaf => exact Nat.zero_le _
  | ask p no yes neg pos =>
    obtain ⟨⟨xs,hx,miss⟩,_,left,right⟩ := pruned
    obtain ⟨len,wt⟩ := valid xs hx
    have bound := avoid_bound (p.length_eq.trans len.symm) miss
    exact Nat.max_le.mpr ⟨by omega,Nat.max_le.mpr
      ⟨neg left (fun ys hy => valid ys hy.1),pos right (fun ys hy => valid ys hy.1)⟩⟩

/-- Tighten the resource bounds on a single instance without changing its height. -/
theorem trim (s : Joint w b z n d h) :
    Joint (min w (n-d)) (min b h) (min b z) n d h := by
  obtain ⟨u,hu,wu,pruned,ok⟩ := s.limit.exists_tree
  have width := width_le_good pruned (d := d) (fun _ hx => hx)
  apply iff_exists_tree.mpr
  refine ⟨u,Nat.le_min.mpr ⟨wu,width⟩,?_⟩
  intro xs hn hd
  obtain ⟨eq,charge,score⟩ := ok xs hn hd
  have ht := Nat.le_trans (tests_le_height u xs) hu
  exact ⟨eq,ht,Nat.le_min.mpr ⟨charge,Nat.le_trans (large_le_tests u xs) ht⟩,score⟩

theorem Zone.truncated
    (zone : Zone (min w (2*r)) (min b (3*r-2)) z r c) : Zone w b z r c := by
  intro n d hd dr dn near s
  exact zone hd dr dn near (JointTree.expand s.trim (by omega) (by omega) (by omega))

/-- At all counts beyond the smaller allowance the width can be capped at
twice the determining count, and the total charge at three times it minus two.
These bounds are independent of both n and d. -/
theorem truncate (hw : 2 ≤ w) (less : min b z < d) (dn : d < n) :
    Joint w b z n d h ↔
    Joint (min w (2*(min b z+1))) (min b (3*min b z+1)) (min b z) n d h := by
  let r := min b z + 1
  have hr : 1 ≤ r := by omega
  have width : 2 ≤ min w (2*r) := by omega
  rw [show 3*min b z+1 = 3*r-2 by omega]
  constructor
  · intro t
    obtain ⟨k,s⟩ := exists_last (min w (2*r)) (min b (3*r-2)) (min b z) r width hr
    have zone : Zone w b (min b z) r (3*r-k) := Zone.truncated (s.zone width)
    have bound := Zone.lower zone (Nat.le_refl _) (by omega) less dn t.limit
    exact (s.upper width less).lift bound
  · intro t
    exact JointTree.expand t (Nat.min_le_left _ _) (Nat.min_le_right _ _) (Nat.min_le_left _ _)

end Joint

/-- Even if negative large tests and pool width are unrestricted, a positive
allowance z permits the uniform caps 2z+2 on width and 3z+1 on all large tests. -/
theorem positive_truncate (zd : z < d) (dn : d < n) :
    PositiveOnly z n d h ↔ Joint (2*(z+1)) (3*z+1) z n d h := by
  constructor
  · intro yes
    obtain ⟨w,hw,t⟩ := yes.joint
    have u := (Joint.truncate hw (by omega) dn).mp t
    exact JointTree.expand u (by omega) (by omega) (by omega)
  · exact Joint.positive_only

theorem positive_exact_formula (z : Nat) :
    ∃ k, Joint.Last (2*(z+1)) (3*z+1) z k (z+1) ∧
      ∀ {n d h : Nat}, z < d → d < n →
        (PositiveOnly z n d h ↔ min (n-1) ((n+3*d-(3*(z+1)-k))/2-1) ≤ h) := by
  obtain ⟨k,s,all,_⟩ := Joint.exact_formula (2*(z+1)) (3*z+1) z (by omega)
  rw [Nat.min_eq_right (by omega : z ≤ 3*z+1)] at s all
  exact ⟨k,s,fun zd dn => (positive_truncate zd dn).trans (all zd dn)⟩

#print axioms Joint.exact_formula
#print axioms Joint.truncate
#print axioms positive_truncate
#print axioms positive_exact_formula

end HHW.Budget
