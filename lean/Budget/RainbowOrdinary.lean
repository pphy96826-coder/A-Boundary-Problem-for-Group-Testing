import Budget.RainbowOrdinaryBase

/-!
# The ordinary terms of the terminal criterion

Each ordinary class accounts for one term of the doubled size penalty.
Its excess contacts pay for the vertices discarded before taking pure
colour cliques. A transversal of the unmarked classes avoids all of Z.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph Near Stability

variable {G : Graph.Edges} {Y Z H A B : Labels} {R : Groups} {i : Nat}

theorem mark_le (G : Graph.Edges) (Y Z H : Labels) : mark G Y Z H ≤ 1 := by
  unfold mark
  split <;> omega

theorem mark_one : mark G Y Z H = 1 ↔ ∀ i ∈ meet H Y, 1 ≤ degree G Z i := by
  simp only [mark,List.all_eq_true,decide_eq_true_eq]
  split <;> simp_all

theorem mark_zero : mark G Y Z H = 0 ↔ ∃ i ∈ meet H Y, degree G Z i = 0 := by
  constructor
  · intro zero
    apply Classical.byContradiction
    intro no
    have eq : mark G Y Z H = 1 := mark_one.mpr (fun i m => by
      have ne : degree G Z i ≠ 0 := fun h => no ⟨i,m,h⟩
      omega)
    omega
  · rintro ⟨i,m,none⟩
    have ne : mark G Y Z H ≠ 1 := fun e => by
      have := mark_one.mp e i m
      omega
    have := mark_le G Y Z H
    omega

theorem mark_degree (m : i ∈ meet H Y) : mark G Y Z H ≤ degree G Z i := by
  by_cases marked : mark G Y Z H = 1
  · rw [marked]
    exact mark_one.mp marked i m
  have := mark_le G Y Z H
  omega

theorem sum_u (G : Graph.Edges) (Y Z : Labels) (R : Groups) :
    (R.map (u G Y Z)).sum = (meet R.flatten Y).length + (R.map (mark G Y Z)).sum := by
  induction R with
  | nil => rfl
  | cons H R ih =>
    rw [List.flatten_cons,meet_append,List.length_append,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons,ih,u]
    omega

theorem mem_good : i ∈ good G Y Z H ↔ i ∈ meet H Y ∧ degree G Z i = mark G Y Z H := by
  simp [good]

theorem mem_bad : i ∈ bad G Y Z H ↔ i ∈ meet H Y ∧ degree G Z i ≠ mark G Y Z H := by
  simp [bad]

theorem good_bad (G : Graph.Edges) (Y Z H : Labels) :
    (good G Y Z H ++ bad G Y Z H).Perm (meet H Y) := by
  simpa [good,bad] using
    List.filter_append_perm (fun i => decide (degree G Z i = mark G Y Z H)) (meet H Y)

private theorem charged_filter (G : Graph.Edges) (Z : Labels) (k : Nat)
    (base : ∀ i ∈ A, k ≤ degree G Z i) :
    A.length*k + (A.filter (fun i => decide (degree G Z i ≠ k))).length ≤
      incidences G A Z := by
  induction A with
  | nil => simp [incidences,total]
  | cons i A ih =>
    have hi := base _ (.head _)
    have rest := ih (fun j m => base _ (.tail _ m))
    change _ ≤ degree G Z i + incidences G A Z
    rw [List.length_cons,Nat.succ_mul,List.filter_cons]
    split
    · next yes =>
      have ne := of_decide_eq_true yes
      rw [List.length_cons]
      omega
    omega

/-- One extra edge per discarded vertex, including in the unmarked classes. -/
theorem ordinary_charge (G : Graph.Edges) (Y Z H : Labels) :
    incidences G (meet H Y) Z = (meet H Y).length * mark G Y Z H + eps G Y Z H ∧
    (bad G Y Z H).length ≤ eps G Y Z H := by
  have h := charged_filter G Z (mark G Y Z H) (A:=meet H Y) (fun _ m => mark_degree m)
  change (meet H Y).length * mark G Y Z H + (bad G Y Z H).length ≤ _ at h
  unfold eps
  omega

theorem eps_le_sum (m : H ∈ R) :
    eps G Y Z H ≤ (R.map (eps G Y Z)).sum := by
  induction R with
  | nil => contradiction
  | cons A R ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl | mem
    · omega
    have := ih mem
    omega

theorem good_size (G : Graph.Edges) (Y Z H : Labels) :
    u G Y Z H ≤ (good G Y Z H).length + mark G Y Z H + eps G Y Z H := by
  have len := (good_bad G Y Z H).length_eq
  rw [List.length_append] at len
  have := (ordinary_charge G Y Z H).2
  unfold u
  omega

theorem ordinary_selected (h : H ∈ R) (k : Nat)
    (room : (R.map (eps G Y Z)).sum + k + mark G Y Z H ≤ u G Y Z H) :
    k ≤ (good G Y Z H).length := by
  have := good_size G Y Z H
  have := eps_le_sum (G:=G) (Y:=Y) (Z:=Z) h
  omega

/-- The numerical bound on the ordinary budget gives a representative
    with exactly one contact in a marked class and none otherwise. -/
theorem ordinary_rep (m : H ∈ R)
    (room : (R.map (eps G Y Z)).sum + 1 < u G Y Z H) :
    ∃ i ∈ meet H Y, degree G Z i = mark G Y Z H := by
  have := mark_le G Y Z H
  have := ordinary_selected (G:=G) (Y:=Y) (Z:=Z) m 1 (by omega)
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil (good G Y Z H) (List.length_pos_iff.mp (by omega))
  exact ⟨i,mem_good.mp h⟩

theorem bad_count (G : Graph.Edges) (Y Z : Labels) (R : Groups) :
    (R.map (bad G Y Z)).flatten.length ≤ (R.map (eps G Y Z)).sum := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons H R ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (ordinary_charge G Y Z H).2 ih

theorem sum_eps (G : Graph.Edges) (Y Z : Labels) (R : Groups) :
    incidences G (meet R.flatten Y) Z =
      (R.map (fun H => (meet H Y).length * mark G Y Z H)).sum + (R.map (eps G Y Z)).sum := by
  induction R with
  | nil => rfl
  | cons H R ih =>
    have ha := (ordinary_charge G Y Z H).1
    rw [List.flatten_cons,meet_append,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    simp only [incidences,total,List.map_append,List.sum_append] at ha ih ⊢
    omega

private theorem head_separated (nd : (H++R.flatten).Nodup)
    (apart : Between G (H::R)) (Y : Labels) :
    Separated G (meet H Y) (meet R.flatten Y) := by
  intro i hi j hj
  obtain ⟨A,m,ja⟩ := List.mem_flatten.mp (mem_meet.mp hj).1
  have ih := (mem_meet.mp hi).1
  have ne : H ≠ A := fun e => (nodup_split nd).2.2 _ ih (group_mem m (e ▸ ih))
  exact apart _ (.head _) _ (.tail _ m) ne _ ih _ ja

private theorem tail_between (apart : Between G (H::R)) : Between G R :=
  fun _ a _ b => apart _ (.tail _ a) _ (.tail _ b)

/-- Choose one representative from each unmarked class. Together they
    are independent, and none has any contact with Z. -/
theorem unmarked_picks (loopless : Loopless G) (nd : R.flatten.Nodup)
    (apart : Between G R) (Z : Labels) :
    ∃ W : Labels, W.Nodup ∧ W ⊆ meet R.flatten Y ∧
      W.length + (R.map (mark G Y Z)).sum = R.length ∧
      (∀ v ∈ W, degree G Z v = 0) ∧ Independent G W := by
  induction R with
  | nil => exact ⟨[],by simp [Independent]⟩
  | cons H R ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨_,nr,dis⟩ := nodup_split nd
    obtain ⟨W,nw,sub,len,free,ind⟩ := ih nr (tail_between apart)
    rw [List.flatten_cons,meet_append,List.length_cons,List.map_cons,List.sum_cons]
    have inc := sub.trans (List.subset_append_right (meet H Y) _)
    by_cases marked : mark G Y Z H = 1
    · exact ⟨W,nw,inc,by omega,free,ind⟩
    have := mark_le G Y Z H
    have zero : mark G Y Z H = 0 := by omega
    obtain ⟨i,hi,clear⟩ := mark_zero.mp zero
    have fresh : i ∉ W := fun m =>
      dis _ (mem_meet.mp hi).1 (mem_meet.mp (sub m)).1
    refine ⟨i::W,List.nodup_cons.mpr ⟨fresh,nw⟩,
      List.cons_subset.mpr ⟨List.mem_append_left _ hi,inc⟩,
      by rw [List.length_cons]; omega,?_,?_⟩
    · intro j m
      rcases List.mem_cons.mp m with rfl | h
      · exact clear
      exact free _ h
    exact ind.cons loopless (fun _ m => head_separated nd apart Y _ hi _ (sub m))

/-- A separated block has no incidences to the other block. -/
theorem separated_cost (sep : Separated G A B) : incidences G A B = 0 := by
  induction A with
  | nil => rfl
  | cons i A ih =>
    have eq : degree G B i = 0 := by
      unfold degree
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro j edge m
      exact sep _ (.head _) _ (of_decide_eq_true m) edge
    change degree G B i + incidences G A B = 0
    rw [eq,ih (fun _ m => sep _ (.tail _ m))]

theorem ordinary_local (loopless : Loopless G) (simple : ∀ i, (neighbours i G).Nodup)
    (nd : (meet H Y).Nodup) (cl : Complete G (meet H Y)) (Z : Labels) (q : Nat) :
    incidences G (meet H Y) (meet H Y) + 2*incidences G (meet H Y) Z + q*(q+1) =
      2*(u G Y Z H*q) + offset (u G Y Z H) q + 2*eps G Y Z H := by
  have hi := max_internal loopless simple (meet H Y)
  have lo : (meet H Y).length * (meet H Y).length ≤
      incidences G (meet H Y) (meet H Y) + (meet H Y).length :=
    Turan.total_lower (fun i m => full_bound nd (List.Subset.refl _) cl (u:=i) m)
  have cost := (ordinary_charge G Y Z H).1
  have ek := (offset_formula (u G Y Z H) q).1
  have := mark_le G Y Z H
  rcases (by omega : mark G Y Z H = 0 ∨ mark G Y Z H = 1) with e | e <;>
    simp only [u,e,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.add_mul,Nat.one_mul,
      Nat.mul_one] at cost ek ⊢ <;>
    omega

private theorem add_left (G : Graph.Edges) (A B Z : Labels) :
    incidences G (A++B) Z = incidences G A Z + incidences G B Z := by
  simp only [incidences,total,List.map_append,List.sum_append]

/-- Equation (3) on the union of all ordinary classes. Internal edges
    are counted by both endpoints, cross edges by their ordinary endpoint. -/
theorem ordinary_formula (loopless : Loopless G) (simple : ∀ i, (neighbours i G).Nodup)
    (nd : R.flatten.Nodup) (apart : Between G R)
    (cliques : ∀ H ∈ R, Complete G (meet H Y)) (Z : Labels) (q : Nat) :
    incidences G (meet R.flatten Y) (meet R.flatten Y) +
      2*incidences G (meet R.flatten Y) Z + R.length*(q*(q+1)) =
      2*((R.map (u G Y Z)).sum*q) +
        (R.map (fun H => offset (u G Y Z H) q)).sum + 2*(R.map (eps G Y Z)).sum := by
  induction R with
  | nil => simp [incidences,total,meet]
  | cons H R ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨nh,nr,_⟩ := nodup_split nd
    have rest := ih nr (tail_between apart) (fun _ h => cliques _ (.tail _ h))
    have first := ordinary_local loopless simple (meet_nd nh Y) (cliques _ (.head _)) Z q
    have nt := meet_nd nd Y
    rw [meet_append] at nt
    have split := separate (A:=meet H Y) (B:=meet R.flatten Y)
      simple (List.Perm.refl _) nt
    rw [separated_cost (head_separated nd apart Y)] at split
    rw [List.flatten_cons,meet_append,split,add_left G _ _ Z,List.length_cons,
      Nat.succ_mul R.length,List.map_cons,List.sum_cons,Nat.add_mul (u G Y Z H) _ q,
      List.map_cons,
      List.sum_cons,List.map_cons,List.sum_cons]
    omega

#print axioms unmarked_picks
#print axioms ordinary_formula
#print axioms ordinary_rep
#print axioms ordinary_selected
#print axioms bad_count

end HHW.ExactPairs.Rainbow.Terminal
