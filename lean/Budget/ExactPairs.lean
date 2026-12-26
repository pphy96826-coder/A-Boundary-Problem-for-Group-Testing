import Budget.PairPadding
import Budget.Formula

/-!
# An upper bound with pairs only and no prior good item

Test disjoint pairs (i,n-1-i) until one tests negative or d have tested
positive. In either case there is a known good population member. Resolve
the outstanding positive pairs one by one, using that member to implement
singleton tests. The remaining unrestricted layer is solved using the
zero-budget bound, again with the same padding member.
-/

namespace HHW.ExactPairs

open HHW.Lower (Touch Valid)

namespace Sweep

variable {n d a i j x h r : Nat} {X : List Nat}

/-- Pairs i through a-1 are still marked positive. Resolving each earlier
pair removed one defective and the highest remaining label. -/
def Marked (n d a i : Nat) (X : List Nat) : Prop :=
  Valid (List.range (n-i)) (d-i) [] X ∧
    ∀ j, i ≤ j → j < a → j ∈ X ∨ n-j-1 ∈ X

/-- At the stopping time either a=d, or the next pair tested negative. -/
def Stopped (n d a i : Nat) (X : List Nat) : Prop :=
  Marked n d a i X ∧ (a < d → a ∉ X ∧ n-a-1 ∉ X)

/-- When the high endpoint is good, the low endpoint must be defective.
In that case the low label remains in the reduced population as a known
good position after its defect is removed. -/
private theorem strip (hn : 2*a+1 ≤ n) (ha : a ≤ d) (hi : i < a)
    (hx : Stopped n d a i X) (mem : x ∈ X)
    (choice : x = n-i-1 ∨ (x = i ∧ n-i-1 ∉ X)) :
    Stopped n d a (i+1) (X.erase x) := by
  obtain ⟨⟨⟨nd,sub,len,_⟩, marked⟩, first⟩ := hx
  refine ⟨⟨⟨nd.erase x, ?_, ?_, by simp⟩, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨ne, yx⟩ := nd.mem_erase_iff.mp hy
    have lt := List.mem_range.mp (sub yx)
    have out : y ≠ n-i-1 := by
      intro eq
      rcases choice with top | ⟨_,absent⟩
      · omega
      · exact absent (eq ▸ yx)
    exact List.mem_range.mpr (by omega)
  · rw [List.length_erase_of_mem mem, len]
    omega
  · intro j low high
    rcases marked j (by omega) high with left | right
    · exact .inl (nd.mem_erase_iff.mpr ⟨by omega, left⟩)
    · exact .inr (nd.mem_erase_iff.mpr ⟨by omega, right⟩)
  · exact fun lt => ⟨fun m => (first lt).1 (List.erase_subset m),
      fun m => (first lt).2 (List.erase_subset m)⟩

/-- Lift the terminal strategy back across r pending positive pairs.
The padding label a remains good throughout. -/
private theorem release (hn : 2*a+1 ≤ n) (ha : a ≤ d)
    (tail : Budget.Tree 0 h (Stopped n d a a))
    (clear : ∀ X, Stopped n d a a X → a ∉ X) (eq : i+r = a) :
    Budget.Tree 0 (h+r) (Stopped n d a i) ∧ ∀ X, Stopped n d a i X → a ∉ X := by
  induction r generalizing i with
  | zero =>
    have : i = a := by omega
    subst i
    exact ⟨tail,clear⟩
  | succ r ih =>
    obtain ⟨next, pad⟩ := ih (i := i+1) (by omega)
    let z := n-i-1
    have yes : ∀ X, Stopped n d a i X → z ∈ X → Stopped n d a (i+1) (X.erase z) :=
      fun _ hx mem => strip hn ha (by omega) hx mem (.inl rfl)
    have no : ∀ X, Stopped n d a i X → z ∉ X →
        i ∈ X ∧ Stopped n d a (i+1) (X.erase i) := by
      intro X hx miss
      have mem := (hx.1.2 i (Nat.le_refl _) (by omega)).resolve_right miss
      exact ⟨mem,strip hn ha (by omega) hx mem (.inr ⟨rfl,miss⟩)⟩
    constructor
    · refine Budget.Tree.ask [z] (Nat.le_refl _) (.inl (by simp)) ?_ ?_
      · apply Budget.restore (a := i) next
        rintro X ⟨hx, miss⟩
        exact ⟨hx.1.1.1,no X hx (fun mem => miss ⟨z,mem,List.mem_cons_self⟩)⟩
      · apply Budget.restore (a := z) next
        rintro X ⟨hx, y, yx, yz⟩
        have mem : z ∈ X := (List.mem_singleton.mp yz) ▸ yx
        exact ⟨hx.1.1.1,mem,yes X hx mem⟩
    · intro X hx ax
      by_cases mem : z ∈ X
      · exact pad _ (yes X hx mem) (hx.1.1.1.mem_erase_iff.mpr ⟨by omega,ax⟩)
      · exact pad _ (no X hx mem).2 (hx.1.1.1.mem_erase_iff.mpr ⟨by omega,ax⟩)

/-- The untruncated pair bound also works in the one-element residual case. -/
private theorem residual (m e : Nat) (he : 1 ≤ e) :
    Budget.Solvable 0 m e ((m+3*e)/2-1) := by
  by_cases lt : e < m
  · exact ((Budget.last_one 0).upper (by decide) he lt).lift (by omega)
  · exact (Budget.individual _ _ _).lift (by omega)

/-- Once all positive pairs have been resolved, a negative pair deletes
two labels. Swap a with the last available label to close the single hole. -/
private theorem terminal (step : a < d → 2*a+2 ≤ n) (ha : a ≤ d)
    (room : a < d → (n-a-2+3*(d-a))/2-1 ≤ h) :
    Budget.Tree 0 h (Stopped n d a a) ∧ ∀ X, Stopped n d a a X → a ∉ X := by
  by_cases lt : a < d
  · have := step lt
    refine ⟨?_,fun _ hx => (hx.2 lt).1⟩
    let m := n-a-2
    have up := (residual m (d-a) (by omega)).lift (room lt)
    apply Budget.Split.swapTree a m up
    intro X hx
    obtain ⟨⟨⟨nd,sub,len,_⟩,_⟩, clear⟩ := hx
    obtain ⟨ax,zx⟩ := clear lt
    refine ⟨Budget.Split.nodup_swap _ _ nd, ?_, by simp [len], by simp⟩
    intro y hy
    obtain ⟨j, jx, rfl⟩ := List.mem_map.mp hy
    have tail := List.mem_range.mp (sub jx)
    have ne : j ≠ n-a-1 := fun e => zx (e ▸ jx)
    exact Budget.Split.into_smaller (List.mem_range.mpr (by omega : a < m+1))
      (List.mem_range.mpr (by omega : j < m+1)) (fun e => ax (e ▸ jx))
  · have empty : ∀ X, Stopped n d a a X → X = [] := by
      intro X hx
      apply List.length_eq_zero_iff.mp
      rw [hx.1.1.2.2.1]
      omega
    constructor
    · apply Budget.Tree.leaf
      intro X Y hx hy
      rw [empty X hx, empty Y hy]
    · intro X hx
      rw [empty X hx]
      simp

/-- At the first negative, or after d positives, the continuation uses
two distinct original items at every query, including all padded ones. -/
private theorem finish (hn : 2*a+1 ≤ n) (step : a < d → 2*a+2 ≤ n)
    (ha : a ≤ d) (enough : a ≤ h)
    (room : a < d → (n-a-2+3*(d-a))/2-1+a ≤ h) :
    Tree n h (Stopped n d a 0) := by
  obtain ⟨tail,clear⟩ := terminal (h := h-a) step ha (fun lt => by have := room lt; omega)
  obtain ⟨t,pad⟩ := release hn ha tail clear (i := 0) (r := a) (by omega)
  exact padded (by omega : a < n) (fun X hx => hx.1.1.2.1) pad (t.lift (by omega))

theorem run {k : Nat} (hk : k ≤ d) (hn : 2*k ≤ n)
    (hh : (n+3*d)/2-1 ≤ h) (last : Tree n (h-k) (Marked n d k 0))
    (eq : a+r = k) : Tree n (h-a) (Marked n d a 0) := by
  induction r generalizing a with
  | zero =>
    have : a = k := by omega
    subst a
    exact last
  | succ r ih =>
    rw [show h-a = h-(a+1)+1 by omega]
    refine Tree.ask a (n-a-1) (by omega) (by omega) (by omega) ?_ ?_
    · refine Tree.mono (finish (a := a) (n := n) (d := d) (by omega) (fun _ => by omega)
        (by omega) (by omega) (fun _ => by omega)) ?_
      rintro X ⟨hx,miss⟩
      exact ⟨hx,fun _ => ⟨fun m => miss ⟨a,m,by simp⟩,fun m => miss ⟨n-a-1,m,by simp⟩⟩⟩
    · apply Tree.mono (ih (a := a+1) (by omega))
      rintro X ⟨hx, z, zx, zq⟩
      refine ⟨hx.1, ?_⟩
      intro j low high
      by_cases old : j < a
      · exact hx.2 j low old
      · rw [show j = a by omega]
        rcases List.mem_cons.mp zq with rfl | hi
        · exact .inl zx
        · exact .inr ((List.mem_singleton.mp hi) ▸ zx)

theorem all_positive (hn : 2*d+1 ≤ n) :
    Tree n ((n+3*d)/2-1-d) (Marked n d d 0) := by
  refine Tree.mono (finish (a := d) (d := d) hn (fun lt => by omega)
    (Nat.le_refl _) (by omega) (fun lt => by omega)) ?_
  exact fun X hx => ⟨hx,fun lt => False.elim (by omega)⟩

end Sweep

/-- Up to k disjoint pairs may be tried before switching to a separate
continuation for k positive answers. Every earlier negative branch costs
at most the untruncated pair bound. -/
theorem of_last {n d h k : Nat} (hk : k ≤ d) (hn : 2*k ≤ n)
    (hh : (n+3*d)/2-1 ≤ h) (last : Tree n (h-k) (Sweep.Marked n d k 0)) :
    Solvable n d h := by
  apply Tree.mono (Sweep.run hk hn hh last (a := 0) (r := k) (by omega))
  exact fun X hx => ⟨hx,fun _ _ lt => False.elim (by omega)⟩

/-- Strict pairs alone meet the untruncated pair bound throughout n ≥ 2d+1. -/
theorem upper {n d : Nat} (_hd : 1 ≤ d) (hn : 2*d+1 ≤ n) :
    Solvable n d ((n+3*d)/2-1) :=
  of_last (Nat.le_refl _) (by omega) (Nat.le_refl _) (Sweep.all_positive hn)

end HHW.ExactPairs
