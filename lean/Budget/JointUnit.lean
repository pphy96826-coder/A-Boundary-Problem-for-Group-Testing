import Budget.JointFormula

/-!
# Stability under simultaneous changes of both allowances

Allow one more large test and one more positive large test, keeping the
pool width fixed. The last sample size for individual optimality falls by
at most one. Iterating gives the maximum of the two increments as a bound,
including when the determining defect count changes.
-/

namespace HHW.Budget.Joint

variable {w v b z a p n d h r c k j m : Nat}

private theorem reduce_size (s : Joint w b z n d h) (le : m ≤ n) :
    Joint w b z m d h := by
  induction le with
  | refl => exact s
  | step _ ih => exact ih s.down_n

/-- Retain both residual allowances on a positive branch. -/
theorem first_both (hd : d+1 < n+1) (s : Joint w b z (n+1) (d+1) (h+1)) :
    ∃ a p q, a ≤ b ∧ p ≤ z ∧ (q ≤ 2 ∨ a < b ∧ p < z) ∧
      Joint w b z (n+1-q) (d+1) h ∧
      (2 ≤ q → ∃ k, h = k+1 ∧ Joint w a p n d k) := by
  cases s with
  | leaf one =>
    obtain ⟨_, hk, _⟩ := compressFull hd (.leaf one : JointTree w b z 0 _)
    omega
  | @ask _ _ a p _ _ pool _ charge pos small no yes =>
    let q := (List.range (n+1)).filter (fun i => i ∈ pool)
    have sub : q ⊆ List.range (n+1) := (List.filter_sublist ..).subset
    have nd : q.Nodup := List.nodup_range.sublist (List.filter_sublist ..)
    have qp : q ⊆ pool := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
    have len := nd.length_le_of_subset qp
    refine ⟨a, p, q.length, charge, pos, small.imp_left (Nat.le_trans len ·), ?_, ?_⟩
    · apply negative sub nd
      apply (no.weaken charge (Nat.le_refl _)).mono
      rintro X ⟨hx, miss⟩
      refine ⟨hx, ?_⟩
      rintro ⟨i, ix, ip⟩
      exact miss ⟨i, ix, List.mem_filter.mpr ⟨hx.2.1 ix, decide_eq_true ip⟩⟩
    · intro big
      apply positive hd sub nd big
      apply yes.mono
      rintro X ⟨hx, i, ix, iq⟩
      exact ⟨hx, i, ix, qp iq⟩

/-- At the first large positive test, replace it by a pair after
trimming the population to two more than the height. -/
private theorem Zone.before_charge (zone : Zone w b z r c) (hw : 2 ≤ w)
    (hd : 1 ≤ d) (dr : d ≤ r) (dn : d < n) (short : h+2 ≤ n)
    (edge : h+2+c ≤ 3*d) (slack : h+2 = n → h+3+c ≤ 3*d)
    (s : Joint w (b+1) (z+1) n d h) : False := by
  induction h using Nat.strongRecOn generalizing n d with
  | ind h ih =>
    have twice := Budget.twice_bad dn short s.toCapped.forget
    cases d with
    | zero => omega
    | succ d =>
      cases n with
      | zero => omega
      | succ n =>
        cases h with
        | zero => omega
        | succ h =>
          obtain ⟨a,p,q,ab,pz,small,neg,pos⟩ := first_both dn s
          by_cases takeNo : q ≤ 1 ∨ (q = 2 ∧ h+1+3 ≤ n+1)
          · exact ih h (by omega) hd dr (by omega) (by omega) (by omega) (by omega) neg
          obtain ⟨u,cost,t⟩ := pos (by omega)
          rcases small with pairSize | charged
          · exact ih u (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (t.weaken ab pz)
          · have rem : Joint w b z (h+1+1) d u :=
              (reduce_size t (by omega)).weaken (by omega) (by omega)
            have pad : Joint w b z (h+1) (d+1) (u+1) := (individual hw).lift (by omega)
            have new := pair hw pad rem
            exact zone hd dr (by omega : d+1 < h+1+2) edge (new.lift (by omega))

theorem Zone.next (zone : Zone w b z r c) (hw : 2 ≤ w) :
    Zone w (b+1) (z+1) r (c+1) := by
  intro n d hd dr dn near s
  exact Zone.before_charge zone hw hd dr dn (by omega) (by omega) (by omega) s

theorem Zone.increase (zone : Zone w b z r c) (hw : 2 ≤ w) (j : Nat) :
    Zone w (b+j) (z+j) r (c+j) := by
  induction j with
  | zero => exact zone
  | succ j ih => exact Zone.next ih hw

/-- Relaxing any resource restriction cannot advance the last point of
individual optimality. -/
theorem Last.relax (s : Last w b z k d) (t : Last v a p m d)
    (hw : 2 ≤ w) (wv : w ≤ v) (ba : b ≤ a) (zp : z ≤ p) : m ≤ k :=
  (s.iff hw t.1).mp (fun u => t.2.1 (JointTree.expand u ba zp wv))

/-- The maximum of the two increments controls the boundary displacement. -/
theorem Last.change (s : Last w b z k d) (t : Last w a p m d)
    (hw : 2 ≤ w) : k ≤ m + max (a-b) (p-z) := by
  have hd := s.positive
  have dm := t.1
  have bd := s.bounds hw
  let j := max (a-b) (p-z)
  have next : Zone w (b+j) (z+j) d (3*d-k+j) :=
    Zone.increase (s.zone hw) hw j
  apply Nat.le_of_not_gt
  intro lt
  exact next hd (Nat.le_refl _) (by omega : d < m+1) (by omega)
    ((t.2.2.weaken (by omega) (by omega)).lift (by omega))

theorem Last.one_change (s : Last w b z k d) (t : Last w (b+1) (z+1) m d)
    (hw : 2 ≤ w) : m ≤ k ∧ k ≤ m+1 :=
  ⟨s.relax t hw (Nat.le_refl _) (by omega) (by omega),by
    have := s.change t hw
    omega⟩

/-- The same inequality holds for the eventual deficits even when the
two determining defect counts differ. No ordering of budgets is required. -/
theorem Last.deficit_change (s : Last w b z k (min b z+1))
    (t : Last w a p m (min a p+1)) (hw : 2 ≤ w) :
    3*(min a p+1)-m ≤ 3*(min b z+1)-k + max (a-b) (p-z) := by
  let d := max (min b z) (min a p) + 1
  obtain ⟨u,left⟩ := exists_last w b z d hw (by omega)
  obtain ⟨v,right⟩ := exists_last w a p d hw (by omega)
  rw [← s.stable left hw (by omega), ← t.stable right hw (by omega)]
  have := left.change right hw
  omega

/-- The eventual deficit is monotone even if the width bound changes. -/
theorem Last.deficit_mono (s : Last w b z k (min b z+1))
    (t : Last v a p m (min a p+1)) (hw : 2 ≤ w)
    (wv : w ≤ v) (ba : b ≤ a) (zp : z ≤ p) :
    3*(min b z+1)-k ≤ 3*(min a p+1)-m := by
  obtain ⟨u,left⟩ := exists_last w b z (min a p+1) hw (by omega)
  rw [← s.stable left hw (by omega)]
  exact Nat.sub_le_sub_left (left.relax t hw wv ba zp) _

/-- At every count the deficit is at most the smaller allowance. -/
theorem Last.deficit_le (t : Last w b z k d) (hw : 2 ≤ w) : 3*d-k ≤ min b z := by
  have hd := t.positive
  have base : ∀ a p, min a p = 0 → ∃ u, Last w a p u d ∧ 3*d = u := by
    intro a p zero
    obtain ⟨u,s⟩ := exists_last w a p d hw hd
    obtain ⟨v,r⟩ := exists_last w a p (min a p+1) hw (by omega)
    have stable := r.stable s hw (by omega)
    have := r.bounds hw
    have := s.bounds hw
    exact ⟨u,s,by omega⟩
  obtain ⟨u,left,x⟩ := base 0 z (by omega)
  obtain ⟨v,right,y⟩ := base b 0 (by omega)
  have := left.change t hw
  have := right.change t hw
  omega

#print axioms Zone.next
#print axioms Last.change
#print axioms Last.one_change
#print axioms Last.deficit_change
#print axioms Last.deficit_mono
#print axioms Last.deficit_le

end HHW.Budget.Joint
