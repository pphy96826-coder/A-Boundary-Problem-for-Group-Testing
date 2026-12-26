import Upper.Bits
import Basic

namespace HHW.Upper

variable {b u d h i j : Nat} {ps : List Nat}

/-- Every test on a projection can be replayed on the original masks. -/
private theorem project {P R : Nat → Prop} (t : Can h P) (q : Nat)
    (incl : ∀ x, R x → P (diff x q))
    (inj : ∀ x y, R x → R y → diff x q = diff y q → x = y) :
    Can h R := by
  have sim (p x : Nat) : hit (diff p q) x = hit p (diff x q) := by
    have he : diff p q &&& x = p &&& diff x q := by
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, bit_diff]
      cases p.testBit k <;> cases x.testBit k <;> cases q.testBit k <;> rfl
    rw [hit, hit, he]
  induction t generalizing R with
  | leaf one =>
    exact .leaf fun x y hx hy => inj x y hx hy (one _ _ (incl x hx) (incl y hy))
  | ask p _ _ no yes =>
    apply Can.ask (diff p q)
    · exact no (fun x hx => ⟨incl x hx.1, (sim p x).symm.trans hx.2⟩)
        (fun x y hx hy => inj x y hx.1 hy.1)
    · exact yes (fun x hx => ⟨incl x hx.1, (sim p x).symm.trans hx.2⟩)
        (fun x y hx hy => inj x y hx.1 hy.1)

private theorem narrow {P R : Nat → Prop} (t : Can h P) (subfam : ∀ x, R x → P x) :
    Can h R := by
  apply project t 0
  · intro x hx
    simpa [diff] using subfam x hx
  · intro x y _ _
    simp [diff]

theorem of_goal {n : Nat} (t : goal n (2^n-1) d h []) : Solvable n d h := by
  apply narrow t
  intro x hx
  obtain ⟨bd, count⟩ := mem_masks_iff_bits.mp hx
  exact ⟨bd, by rw [sub, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt bd],
    (wt_eq_count _ _).trans count, by simp⟩

theorem splitRule (q : Nat)
    (neg : goal b (diff u q) d h ps) (pos : goal b u d h (q :: ps)) :
    goal b u d (h+1) ps := by
  apply Can.ask q
  · apply narrow neg
    rintro x ⟨⟨bd, sx, cnt, cond⟩, miss⟩
    refine ⟨bd, sub_bits.mpr ?_, cnt, cond⟩
    intro k hk
    have zero : q &&& x = 0 := by simpa [hit] using miss
    have hq := congrArg (fun z : Nat => z.testBit k) zero
    simp only [Nat.testBit_and, hk, Bool.and_true, Nat.zero_testBit] at hq
    simp [sub_bits.mp sx k hk, hq]
  · apply narrow pos
    rintro x ⟨⟨bd, sx, cnt, cond⟩, yes⟩
    exact ⟨bd, sx, cnt, by simpa using And.intro yes cond⟩

/-- Pools meeting the removed set may be forgotten. This can only enlarge
    the residual family that a continuation must handle. -/
def keep (ps : List Nat) (r : Nat) : List Nat :=
  ps.filter fun p => p &&& r == 0

def known (u : Nat) (ps : List Nat) (q : Nat) : Bool :=
  ps.any fun p => p &&& u == q

private theorem knownHit {x q : Nat} (ok : known u ps q = true)
    (hx : legal b u d ps x) : hit q x = true := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp ok
  rw [← eq_of_beq e, hit, Nat.and_assoc, Nat.and_comm u x, hx.2.1]
  exact hx.2.2.2 p hp

private theorem hitOne (x i : Nat) : hit (2^i) x = x.testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [hit, bne_iff_ne]
  constructor
  · intro ne
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero ne
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hk
    exact hk.1 ▸ hk.2
  · intro ht he
    have := congrArg (fun z : Nat => z.testBit i) he
    simp [ht] at this

private theorem hitPair {x : Nat} (hp : hit (2^i ||| 2^j) x = true) :
    x.testBit i = true ∨ x.testBit j = true := by
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero (show (2^i ||| 2^j) &&& x ≠ 0 by
    simpa [hit] using hp)
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
  rcases hk with ⟨e | e, hm⟩
  · exact .inl (e ▸ hm)
  · exact .inr (e ▸ hm)

/-- A known bad bit can be removed without asking a question. The remaining
    support may also contain any extra positions, filled with zeros. -/
private theorem removeBad {R : Nat → Prop} {v r : Nat}
    (tree : goal b v d h (keep ps r))
    (contains : r.testBit i = true)
    (inc : ∀ x, R x → legal b u (d+1) ps x)
    (bad : ∀ x, R x → x.testBit i = true)
    (support : ∀ x, R x → sub (diff x (2^i)) v) : Can h R := by
  apply project tree (2^i)
  · intro x hx
    have ⟨hxlt, _, count, cond⟩ := inc x hx
    refine ⟨Nat.xor_lt_two_pow hxlt (Nat.lt_of_le_of_lt Nat.and_le_left hxlt),
      support x hx, Nat.add_right_cancel ((wt_erase hxlt (bad x hx)).trans count), ?_⟩
    intro p hp
    obtain ⟨mem, missed⟩ := List.mem_filter.mp hp
    have he : p &&& diff x (2^i) = p &&& x := by
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hik : i = k
      · subst k
        have notin := congrArg (fun z : Nat => z.testBit i) (eq_of_beq missed)
        simp only [Nat.testBit_and, contains, Bool.and_true, Nat.zero_testBit] at notin
        simp [notin]
      · simp [hik]
    rw [hit, he]
    exact cond p mem
  · intro x y hx hy e
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hik : i = k
    · subst k
      rw [bad _ hx, bad _ hy]
    · have hh := congrArg (fun z : Nat => z.testBit k) e
      simpa [hik] using hh

private theorem sub_removed {x : Nat} (i : Nat) (s : sub x u) :
    sub (diff x (2^i)) (diff u (2^i)) := by
  apply sub_bits.mpr
  intro k hk
  simp only [bit_diff, Bool.and_eq_true] at hk ⊢
  exact ⟨sub_bits.mp s k hk.1, hk.2⟩

theorem pinRule (i : Nat) (ok : known u ps (2^i) = true)
    (t : goal b (diff u (2^i)) d h (keep ps (2^i))) :
    goal b u (d+1) h ps := by
  apply removeBad (i := i) t (by simp) (fun _ hx => hx)
  · intro x hx
    rw [← hitOne]
    exact knownHit ok hx
  · intro x hx
    exact sub_removed i hx.2.1

/-- A positive pair permits one singleton test. The negative branch deletes
    the other bad bit and fills its place with a known good bit. -/
theorem pairRule (i j : Nat) (ok : known u ps (2^i ||| 2^j) = true)
    (t : goal b (diff u (2^i)) d h (keep ps (2^i ||| 2^j))) :
    goal b u (d+1) (h+1) ps := by
  apply Can.ask (2^i)
  · apply removeBad (i := j) t (by simp) (fun _ hx => hx.1)
    · intro x hx
      exact (hitPair (knownHit ok hx.1)).resolve_left (by rw [← hitOne, hx.2]; decide)
    · intro x hx
      apply sub_bits.mpr
      intro k hk
      simp only [bit_diff, Bool.and_eq_true] at hk ⊢
      refine ⟨sub_bits.mp hx.1.2.1 k hk.1, ?_⟩
      have hi : i ≠ k := by
        intro e
        have miss := hx.2
        rw [hitOne, e, hk.1] at miss
        contradiction
      simp [hi]
  · apply removeBad (i := i) t (by simp) (fun _ hx => hx.1)
    · intro x hx
      rw [← hitOne]
      exact hx.2
    · intro x hx
      exact sub_removed i hx.1.2.1

end HHW.Upper
