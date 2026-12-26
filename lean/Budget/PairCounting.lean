import Budget.PairEven

/-!
# Counting along a positive path for tests of size two

Each negative outcome can account for at most binom (n-2) d inputs.
When at least three items are good, two incident tests exclude
overlapping families of inputs, so attaining the sum of the separate
counts is possible only for disjoint pairs.
-/

namespace HHW.ExactPairs

open HHW.Lower (Touch Valid avoid count count_split binom)

variable {n d h k a b : Nat} {U : List Nat} {R : List (List Nat)}

namespace Counting

private theorem count_empty : count U d [] = binom U.length d := rfl

private theorem positive (le : d ≤ n) : 0 < binom n d := by
  induction n generalizing d with
  | zero =>
    rw [show d = 0 by omega]
    simp
  | succ n ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [Lower.binom_succ]
      have := ih (by omega : d ≤ n)
      omega

private theorem monotone {S : List (List Nat)} (sub : S ⊆ R) :
    count U d R ≤ count U d S := by
  induction U generalizing d S R with
  | nil =>
    cases d with
    | zero =>
      rw [Lower.count_zero,Lower.count_zero]
      split
      · next e =>
          have : S = [] := List.eq_nil_of_subset_nil (e ▸ sub)
          simp [this]
      · omega
    | succ => simp
  | cons u U ih =>
    cases d with
    | zero =>
      rw [Lower.count_zero,Lower.count_zero]
      split
      · next e =>
          have : S = [] := List.eq_nil_of_subset_nil (e ▸ sub)
          simp [this]
      · omega
    | succ d =>
      rw [Lower.count_step,Lower.count_step]
      refine Nat.add_le_add (ih sub) (ih ?_)
      intro p hp
      obtain ⟨mem,miss⟩ := List.mem_filter.mp hp
      exact List.mem_filter.mpr ⟨sub mem,miss⟩

private theorem double_erase (nd : U.Nodup) :
    avoid U [a,b] = (U.erase a).erase b := by
  rw [avoid,(nd.erase a).erase_eq_filter b,nd.erase_eq_filter a,List.filter_filter]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [and_comm]

private theorem erase_one : U.length ≤ (U.erase a).length+1 := by
  by_cases hit : a ∈ U
  · rw [List.length_erase_of_mem hit]
    omega
  · rw [List.erase_of_not_mem hit]
    omega

private theorem length_pair (ha : a < n) (hb : b < n) (ne : a ≠ b) :
    (avoid (List.range n) [a,b]).length = n-2 := by
  have miss : b ∈ (List.range n).erase a :=
    List.nodup_range.mem_erase_iff.mpr ⟨Ne.symm ne,List.mem_range.mpr hb⟩
  rw [double_erase List.nodup_range,List.length_erase_of_mem miss,
    List.length_erase_of_mem (List.mem_range.mpr ha), List.length_range]
  omega

private theorem loss (ha : a < n) (hb : b < n) (ne : a ≠ b) :
    count (avoid (List.range n) [a,b]) d R ≤ binom (n-2) d := by
  have le := monotone (U := avoid (List.range n) [a,b]) (d := d)
    (show [] ⊆ R by simp)
  rwa [count_empty,length_pair ha hb ne] at le

private theorem overlap {x y : Nat} (ha : a < n) (hb : b < n) (ne : a ≠ b)
    (space : d+3 ≤ n) (prior : [x,y] ∈ R) (meet : x ∈ [a,b] ∨ y ∈ [a,b]) :
    count (avoid (List.range n) [a,b]) d R < binom (n-2) d := by
  let V := avoid (List.range n) [a,b]
  have len : V.length = n-2 := length_pair ha hb ne
  have miss : ∀ z ∈ [a,b], z ∉ V := by
    intro z h hit
    exact of_decide_eq_true (List.mem_filter.mp hit).2 h
  have nd : V.Nodup := List.Pairwise.filter _ List.nodup_range
  have room : d ≤ (avoid V [x,y]).length := by
    rw [double_erase nd]
    rcases meet with ax | ay
    · rw [List.erase_of_not_mem (miss x ax)]
      have := erase_one (U := V) (a := y)
      omega
    · have ny : y ∉ V.erase x := fun hy => miss y ay (List.erase_subset hy)
      rw [List.erase_of_not_mem ny]
      have := erase_one (U := V) (a := x)
      omega
  have sub : [[x,y]] ⊆ R := by simpa using prior
  have le := monotone (U := V) (d := d) sub
  have split := count_split V d [] [x,y]
  rw [count_empty,count_empty,len] at split
  have := positive room
  change count V d R < _
  omega

private theorem step (size : 2 ≤ n)
    (t : Tree n (h+1) (Valid (List.range n) d R)) :
    ∃ a b, a < n ∧ b < n ∧ a ≠ b ∧
      Tree n h (Valid (List.range n) d ([a,b] :: R)) := by
  have old : ∀ a b X, Valid (List.range n) d ([a,b] :: R) X →
      Valid (List.range n) d R X :=
    fun _ _ _ hx => ⟨hx.1,hx.2.1,hx.2.2.1,fun p hp => hx.2.2.2 p (.tail _ hp)⟩
  cases t with
  | leaf one =>
    exact ⟨0,1,by omega,by omega,by decide,
      .leaf (fun X Y hx hy => one _ _ (old _ _ X hx) (old _ _ Y hy))⟩
  | ask a b ha hb ne _ yes =>
    exact ⟨a,b,ha,hb,ne,yes.mono (fun X hx =>
      ⟨old a b X hx,hx.2.2.2 [a,b] (.head _)⟩)⟩

private def Tight (n k : Nat) (R : List (List Nat)) : Prop :=
  ∃ A : List Nat, A.Nodup ∧ A.length = 2*k ∧ A ⊆ List.range n ∧
    ∀ p ∈ R, ∀ x ∈ A, x ∉ p

private theorem path (size : 2 ≤ n) (pairs : ∀ p ∈ R, ∃ x y, p = [x,y])
    (t : Tree n (h+k) (Valid (List.range n) d R)) :
    count (List.range n) d R ≤ k * binom (n-2) d + 2^h ∧
    (d+3 ≤ n → count (List.range n) d R = k * binom (n-2) d + 2^h → Tight n k R) := by
  induction k generalizing R with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add]
    exact ⟨Lower.count_le List.nodup_range t.forget.forget, fun _ _ =>
      ⟨[],by simp,by simp,by simp,by simp⟩⟩
  | succ k ih =>
    obtain ⟨a,b,ha,hb,ne,yes⟩ := step size t
    have tagged : ∀ p ∈ [a,b] :: R, ∃ x y, p = [x,y] := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | old
      · exact ⟨a,b,rfl⟩
      · exact pairs _ old
    obtain ⟨limit,tight⟩ := ih tagged yes
    have cap := loss (d := d) (R := R) ha hb ne
    rw [count_split _ _ R [a,b],Nat.succ_mul]
    refine ⟨by omega, ?_⟩
    intro enough eq
    obtain ⟨A,nd,len,sub,away⟩ := tight enough (by omega)
    have fresh : ∀ p ∈ R, ∀ z ∈ [a,b], z ∉ p := by
      intro p hp z zq zp
      obtain ⟨x,y,rfl⟩ := pairs _ hp
      have touch : x ∈ [a,b] ∨ y ∈ [a,b] := by
        rcases List.mem_cons.mp zp with rfl | zh
        · exact .inl zq
        · exact .inr ((List.mem_singleton.mp zh) ▸ zq)
      have := overlap (d := d) ha hb ne enough hp touch
      omega
    refine ⟨a :: b :: A, ?_, by simp [len]; omega, ?_, ?_⟩
    · have na : a ∉ A := fun h => away _ (.head _) a h (by simp)
      have nb : b ∉ A := fun h => away _ (.head _) b h (by simp)
      simp [ne,na,nb,nd]
    · exact List.cons_subset.mpr ⟨List.mem_range.mpr ha,
        List.cons_subset.mpr ⟨List.mem_range.mpr hb,sub⟩⟩
    · intro p hp x hx
      rcases List.mem_cons.mp hx with rfl | rest
      · exact fresh p hp _ (.head _)
      rcases List.mem_cons.mp rest with rfl | mem
      · exact fresh p hp _ (.tail _ (.head _))
      · exact away p (.tail _ hp) x mem

end Counting

/-- A prefix of k pair tests can account for at most k disjoint
    negative-answer classes of the original full size. -/
theorem prefix_bound (size : 2 ≤ n) (t : Solvable n d (h+k)) :
    Lower.binom n d ≤ k * Lower.binom (n-2) d + 2^h ∧
    (d+3 ≤ n → n < 2*k → Lower.binom n d < k * Lower.binom (n-2) d + 2^h) := by
  obtain ⟨cap,tight⟩ := Counting.path (k := k) (h := h) size (by simp) t
  rw [Counting.count_empty,List.length_range] at cap tight
  refine ⟨cap, ?_⟩
  intro enough many
  apply Nat.lt_of_le_of_ne cap
  intro eq
  obtain ⟨A,nd,len,sub,_⟩ := tight enough eq
  have le := nd.length_le_of_subset sub
  rw [len,List.length_range] at le
  omega

theorem four : Exact 4 2 5 := by
  refine ⟨even_small_upper (by decide : 2 ≤ 2) (by decide), ?_⟩
  intro t ht s
  have cap := (prefix_bound (k := 4) (h := 0) (by decide : 2 ≤ 4)
    (s.lift (by omega))).1
  exact (by decide : ¬ (Lower.binom 4 2 ≤ 4 * Lower.binom (4-2) 2 + 2^0)) cap

theorem six : Exact 6 3 7 := by
  refine ⟨even_small_upper (by decide : 2 ≤ 3) (by decide), ?_⟩
  intro t ht s
  have cap := (prefix_bound (k := 4) (h := 2) (by decide : 2 ≤ 6)
    (s.lift (by omega))).2 (by decide) (by decide)
  exact (by decide : ¬ (Lower.binom 6 3 < 4 * Lower.binom (6-2) 3 + 2^2)) cap

/-- Exact optimum throughout the nontrivial half-density range. -/
theorem half (hd : 1 ≤ d) (size : 3 ≤ n) (hn : 2*d ≤ n) :
    Exact n d ((n+3*d)/2-1 + if n = 2*d ∧ d ≤ 3 then 1 else 0) := by
  by_cases more : 2*d+1 ≤ n
  · rw [if_neg (by omega),Nat.add_zero]
    exact formula hd more
  have eq : n = 2*d := by omega
  subst n
  by_cases small : d ≤ 3
  · rw [if_pos ⟨rfl,small⟩]
    rcases (by omega : d = 2 ∨ d = 3) with rfl | rfl
    · exact four
    · exact six
  · rw [if_neg (by omega),Nat.add_zero]
    exact formula_even (by omega)

#print axioms half
#print axioms prefix_bound
#print axioms four
#print axioms six

end HHW.ExactPairs
