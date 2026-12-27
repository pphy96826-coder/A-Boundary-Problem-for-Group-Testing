import Budget.JointStep
import Budget.JointConcrete
import Budget.Formula

/-!
# Physical testing with a width bound alone

The width bound applies to every node of one OR tree. Correctness and
the test count are required only on inputs of the prescribed weight.
-/

namespace HHW.Budget

variable {w v b z n d h k : Nat}

/-- No separate allowance on the number of large pools. -/
def WidthOnly (w n d h : Nat) : Prop :=
  ∃ u : ORTree n, Joint.width u ≤ w ∧ ∀ xs, xs.length = n → xs.count true = d →
      u.eval xs = xs ∧ tests u xs ≤ h

private theorem counters (u : ORTree n) (xs : List Bool) :
    large u xs ≤ tests u xs ∧ positives 3 u xs ≤ tests u xs := by
  induction u with
  | leaf => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | ask p no yes left right =>
    simp only [large,tests,positives,charge,tick]
    split <;> repeat first | omega | split

theorem Joint.width_only (s : Joint w b z n d h) : WidthOnly w n d h := by
  obtain ⟨u,limit,ok⟩ := Joint.iff_exists_tree.mp s
  exact ⟨u,limit,fun xs hn hd => (ok xs hn hd).imp_right And.left⟩

theorem Capped.width_only (s : Capped w b n d h) : WidthOnly w n d h :=
  (Joint.ofCapped s (Nat.le_refl _)).width_only

theorem WidthOnly.iff_joint : WidthOnly w n d h ↔ Joint w h h n d h := by
  constructor
  · rintro ⟨u,wu,ok⟩
    refine Joint.iff_exists_tree.mpr ⟨u,wu,?_⟩
    intro xs hn hd
    obtain ⟨eq,ht⟩ := ok xs hn hd
    obtain ⟨total,pos⟩ := counters u xs
    exact ⟨eq,ht,Nat.le_trans total ht,Nat.le_trans pos ht⟩
  · exact Joint.width_only

theorem WidthOnly.iff_capped : WidthOnly w n d h ↔ Capped w h n d h :=
  ⟨fun s => (WidthOnly.iff_joint.mp s).toCapped, Capped.width_only⟩

theorem WidthOnly.expand (s : WidthOnly w n d h) (wv : w ≤ v) : WidthOnly v n d h := by
  obtain ⟨u,wu,ok⟩ := s
  exact ⟨u,Nat.le_trans wu wv,ok⟩

theorem WidthOnly.lift (s : WidthOnly w n d h) (hk : h ≤ k) : WidthOnly w n d k :=
  ((WidthOnly.iff_capped.mp s).lift hk).width_only

theorem CappedTree.pairs (hw : w ≤ 2) {P : List Nat → Prop} (t : CappedTree w b h P) :
    Tree 0 h P := by
  induction t with
  | leaf one => exact .leaf one
  | ask q size _ _ _ _ no yes =>
    exact .ask q (Nat.le_refl _) (.inl (Nat.le_trans size hw)) no yes

theorem WidthOnly.iff_zero : WidthOnly 2 n d h ↔ Solvable 0 n d h := by
  constructor
  · exact fun s => CappedTree.pairs (Nat.le_refl _) (WidthOnly.iff_capped.mp s)
  · intro t
    have s : Capped 2 0 n d h := CappedTree.pair_only (by decide) t
    exact s.width_only

theorem width_two_iff (hd : 1 ≤ d) (dn : d < n) :
    WidthOnly 2 n d h ↔ min (n-1) ((n+3*d)/2-1) ≤ h := by
  rw [WidthOnly.iff_zero]
  simpa using ((last_one 0).exact_iff (h := h) (by omega : 0 < d) dn)

#print axioms WidthOnly.iff_capped
#print axioms WidthOnly.iff_joint
#print axioms width_two_iff

end HHW.Budget
