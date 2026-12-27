import Scale43.KCount
import Scale43.KMath

/-!
A stronger coefficient comparison for a query meeting a single label
of one triple. Every exterior set avoiding a nonempty exterior query
can be extended by one of its labels, preserving all positive constraints.
The shifted negative contribution may therefore be charged on the
positive side. There is no assumption of independent exterior labels.
-/

namespace HHW.Scale.Weighted
open HHW.Lower HHW.Synchronization

/-- If the positive coefficients dominate the shifted negative ones,
    the second comparison can use the previous coefficient. -/
theorem conv_inject {w x y f g : SeqN}
    (lead : ∀ i, w i ≤ x i)
    (carry : ∀ i, w i + X w i ≤ y i + X x i)
    (embed : ∀ i, X f i ≤ g i) (d : Nat) :
    conv w (fun i => f i + g i) d ≤ conv y f d + conv x g d := by
  let r := fun i => g i - X f i
  have eq : g = fun i => X f i + r i := funext (fun i => (Nat.add_sub_of_le (embed i)).symm)
  have t := conv_le_l carry f d
  have u := conv_le_l lead r d
  rw [eq]
  simp only [conv_add_l,conv_add_r,conv_X_l,conv_X_r] at t ⊢
  omega

#print axioms conv_inject

private theorem weaken_count (U : List Nat) (R S : Pools) (d : Nat) (sub : R ⊆ S) :
    count U d S ≤ count U d R := by
  induction U generalizing R S d with
  | nil =>
    cases d with
    | zero =>
      by_cases e : S = []
      · have r : R = [] := by simpa [e] using sub
        simp [e,r]
      · simp [e]
    | succ d => simp
  | cons u U ih =>
    cases d with
    | zero =>
      by_cases e : S = []
      · have r : R = [] := by simpa [e] using sub
        simp [e,r]
      · simp [e]
    | succ d =>
      rw [count_step, count_step]
      exact Nat.add_le_add (ih _ _ _ sub)
        (ih _ _ _ (fun _ m => List.mem_filter.mpr
          ⟨sub (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩))

/-- The images obtained by adjoining different queried labels are disjoint. -/
private theorem count_inject (U q : List Nat) (R : Pools) (d : Nat) :
    (U.filter (fun x => x ∈ q)).length * count (avoid U q) d R ≤
      count U (d+1) (q :: R) := by
  induction U generalizing R d with
  | nil => simp
  | cons u U ih =>
    let S := R.filter (fun p => u ∉ p)
    have step := ih R d
    rw [count_step]
    by_cases hit : u ∈ q
    · have less : count (avoid U q) d R ≤ count U d R := by
        have split := count_split U d R q
        omega
      have right := Nat.le_trans less (weaken_count U S R d (List.filter_sublist ..).subset)
      simpa [avoid,hit,Nat.succ_mul,S] using Nat.add_le_add step right
    · have av : avoid (u :: U) q = u :: avoid U q := by simp [avoid,hit]
      have red : (q :: R).filter (fun p => u ∉ p) = q :: S := by simp [hit,S]
      have rest : (u :: U).filter (fun x => x ∈ q) = U.filter (fun x => x ∈ q) := by
        simp [hit]
      rw [av,red,rest]
      cases d with
      | zero =>
        rw [count_zero] at step ⊢
        exact Nat.le_trans step (Nat.le_add_right _ _)
      | succ d =>
        rw [count_step u, Nat.mul_add]
        exact Nat.add_le_add step (ih S d)

private theorem more_levels (U : List Nat) (R : Pools) (d : Nat) :
    F U R (d+2) = F U R d + count U (d+2) R := by
  have next : levels (d+2) = levels d ++ [d+2] := by
    have ne : (d+1)%2 ≠ d%2 := by omega
    unfold levels
    rw [List.range_succ, List.range_succ (n := d+1), Nat.add_mod_right]
    simp [List.filter_append, ne]
  simp [F,Components.joint,total,next]

theorem F_many (U q : List Nat) (R : Pools) (d : Nat) :
    (U.filter (fun x => x ∈ q)).length * F (avoid U q) R d ≤ F U (q :: R) (d+1) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have t := count_inject U q R d
    match d with
    | 0 => simpa [F,Components.joint,total,show levels 0 = [0] by decide,
        show levels 1 = [1] by decide] using t
    | 1 =>
      rw [more_levels]
      apply Nat.le_trans _ (Nat.le_add_left _ _)
      simpa [F,Components.joint,total,show levels 1 = [1] by decide] using t
    | j+2 =>
      rw [show j+2+1 = j+1+2 by omega,more_levels,more_levels,Nat.mul_add]
      exact Nat.add_le_add (ih j (by omega)) t

theorem F_inject (U q : List Nat) (R : Pools) :
    F U (q :: R) = (fun _ => 0) ∨
    ∀ i, X (F (avoid U q) R) i ≤ F U (q :: R) i := by
  by_cases active : Touch q U
  · right
    obtain ⟨x,xu,xq⟩ := active
    have nonempty : x ∈ U.filter (fun x => x ∈ q) := List.mem_filter.mpr ⟨xu,decide_eq_true xq⟩
    have one : 1 ≤ (U.filter (fun x => x ∈ q)).length := List.length_pos_of_mem nonempty
    intro i
    cases i with
    | zero => exact Nat.zero_le _
    | succ d => exact Nat.le_trans (Nat.le_mul_of_pos_left _ one) (F_many U q R d)
  · left
    have eq : avoid U q = U := List.filter_eq_self.mpr (fun x xu =>
      decide_eq_true (fun xq => active ⟨x,xu,xq⟩))
    funext d
    have split := congrFun (F_split U R q) d
    rw [eq] at split
    omega

#print axioms F_many
#print axioms F_inject

/-- Contribution of one isolated positive triple when the exterior
    part misses. The constants allow different branch prices. -/
def mixing (a b : Nat) (f : SeqN) : SeqN :=
  fun i => a * Hit f i + b * (X f i + X (X f) i)

private theorem conv_mixing (a b : Nat) (p f : SeqN) :
    conv (mixing a b p) f = conv p (mixing a b f) := by
  unfold mixing Hit
  simp only [conv_add_l,conv_add_r,conv_mul_l,conv_mul_r,conv_X_l,conv_X_r]

private theorem conv_mixing_step (a b : Nat) (p f : SeqN) (n : Nat) :
    conv (mixing a b p) f (n+1) =
      a * conv p (Hit f) (n+1) + b * conv p (fun i => f i + X f i) n := by
  rw [conv_mixing]
  unfold mixing
  simp only [conv_add_r,conv_mul_r,conv_X_r]
  rfl

/-- Use the unit shift when the exterior query is nonempty. -/
theorem single_inject {w p f g : SeqN} {a b : Nat}
    (lead : ∀ i, w i ≤ a * A p i)
    (carry : ∀ i, w i + X w i ≤ mixing a b p i + X (fun j => a * A p j) i)
    (embed : ∀ i, X f i ≤ g i) (n : Nat) :
    conv w (fun i => f i + g i) (n+1) ≤
      a * conv p (fun i => A g i + Hit f i) (n+1) +
      b * conv p (fun i => f i + X f i) n := by
  apply Nat.le_trans (conv_inject lead carry embed (n+1))
  rw [conv_mixing_step,conv_mul_l,conv_A_l,← conv_A_r]
  simp only [conv_add_r,Nat.mul_add]
  omega

/-- With no exterior labels, the lead estimate is unnecessary. -/
theorem single_empty {w p f g : SeqN} {a b : Nat}
    (plain : ∀ i, w i ≤ mixing a b p i)
    (empty : g = fun _ => 0) (n : Nat) :
    conv w (fun i => f i + g i) (n+1) ≤
      a * conv p (fun i => A g i + Hit f i) (n+1) +
      b * conv p (fun i => f i + X f i) n := by
  have up := conv_le_l plain f (n+1)
  rw [conv_mixing_step] at up
  rw [show (fun i => f i + g i) = f by simp [empty]]
  apply Nat.le_trans up
  simp only [conv_add_r, Nat.mul_add]
  omega

#print axioms single_inject
#print axioms single_empty

private theorem exact_price {m a b : Nat} (price : a*2+b = m*2*2) (j h : Nat) :
    a * (m^j * 2^(h+1)) + b * (m^j * 2^h) = m^(j+1) * 2^(h+2) := by
  have left : a * (m^j * 2^(h+1)) = a*2*(m^j * 2^h) := by
    rw [Nat.pow_succ]; ac_rfl
  rw [left,← Nat.add_mul,price,Nat.pow_succ m,Nat.pow_succ 2 (h+1), Nat.pow_succ 2 h]
  ac_rfl

/-- The single-label step for an arbitrary common denominator m. -/
theorem single_budget {w p f g : SeqN} {a b m j h n : Nat}
    (plain : ∀ i, w i ≤ mixing m (m*2) p i)
    (lead : ∀ i, w i ≤ a * A p i)
    (carry : ∀ i, w i + X w i ≤ mixing a b p i + X (fun t => a * A p t) i)
    (price : a*2+b = m*2*2)
    (casesF : g = (fun _ => 0) ∨ ∀ i, X f i ≤ g i)
    (no : conv p (fun i => f i + X f i) n ≤ m^j*2^h)
    (yes : conv p (fun i => A g i + Hit f i) (n+1) ≤ m^j*2^(h+1)) :
    conv w (fun i => f i + g i) (n+1) ≤ m^(j+1)*2^(h+2) := by
  rcases casesF with empty | embed
  · rw [← exact_price (show m*2 + m*2 = m*2*2 by omega) j h]
    exact Nat.le_trans (single_empty plain empty n)
      (Nat.add_le_add (Nat.mul_le_mul_left _ yes) (Nat.mul_le_mul_left _ no))
  · rw [← exact_price price j h]
    exact Nat.le_trans (single_inject lead carry embed n)
      (Nat.add_le_add (Nat.mul_le_mul_left _ yes) (Nat.mul_le_mul_left _ no))

#print axioms single_budget
end HHW.Scale.Weighted
