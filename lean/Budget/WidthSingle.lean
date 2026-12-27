import Budget.WidthBinomial

/-!
# Ordinary one-defective search with three constraints

The B-capacity has a direct meaning in the standard model with no
previous tests. The population can be arbitrary, including the empty
and singleton boundary cases.
-/

namespace HHW.Budget

open Lower (Valid Touch)
open WidthSharp.Greedy

variable {n w b z h : Nat} {I : List Nat} {P : List Nat → Prop}

private theorem single_lower (hw : 1 ≤ w) (t : JointTree w b z h P)
    (nd : I.Nodup) (all : ∀ i ∈ I, P [i]) : I.length ≤ WidthSharp.Greedy.pure w h b z := by
  induction t generalizing I with
  | @leaf b z h P one =>
    have few : I.length ≤ 1 := by
      cases I with
      | nil => decide
      | cons i rest =>
        have sub : i :: rest ⊆ [i] := by
          intro j mj
          exact (one _ _ (all j mj) (all i List.mem_cons_self)).subset List.mem_cons_self
        exact nd.length_le_of_subset sub
    have := pure_min (h := h) (b := b) (z := z) hw
    omega
  | @ask b z c r h P q width cost _ legal _ _ no yes =>
    let f := fun j => decide (j ∈ q)
    have neg := no (I := I.filter (fun j => !f j))
      (nd.sublist (List.filter_sublist ..)) (by
        intro i mi
        obtain ⟨mem,out⟩ := List.mem_filter.mp mi
        have ne : i ∉ q := by simpa [f] using out
        exact ⟨all i mem,by simpa [Touch] using ne⟩)
    have inside : (I.filter f).Nodup := nd.sublist (List.filter_sublist ..)
    have pos := yes inside (by
      intro i mi
      obtain ⟨mem,hit⟩ := List.mem_filter.mp mi
      exact ⟨all i mem,i,List.mem_cons_self,of_decide_eq_true hit⟩)
    have sub : I.filter f ⊆ q := fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    have len := inside.length_le_of_subset sub
    have count := (List.filter_append_perm f I).length_eq
    rw [List.length_append] at count
    have le := WidthSharp.Greedy.first hw (Nat.zero_le _) cost (Nat.le_trans len width)
      (legal.imp_left (Nat.le_trans len ·)) pos
    rw [zero_private,zero_private] at le
    omega

private theorem single_upper (bound : I.length ≤ WidthSharp.Greedy.pure w h b z)
    (all : ∀ X, P X → ∃ i ∈ I, X = [i]) : JointTree w b z h P := by
  induction h generalizing I P b z with
  | zero =>
    rw [WidthSharp.Greedy.pure] at bound
    apply JointTree.leaf
    intro X Y hx hy
    obtain ⟨i,mi,rfl⟩ := all X hx
    obtain ⟨j,mj,rfl⟩ := all Y hy
    have one : I.length = 1 := by have := List.length_pos_of_mem mi; omega
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp one
    rw [List.mem_singleton] at mi mj
    subst i j
    exact List.Perm.refl _
  | succ h ih =>
    let k := block w h b z
    have width : k ≤ w := by
      unfold k block limit
      split <;> omega
    have legal : k ≤ 2 ∨ b-1 < b ∧ z-1 < z := by
      unfold k block limit
      split <;> omega
    have size := List.length_take_le k I
    refine JointTree.ask (I.take k) (Nat.le_trans size width) (c := b-1) (r := z-1)
      (Nat.sub_le ..) (Nat.sub_le ..) (legal.imp_left (Nat.le_trans size ·)) ?_ ?_
    · refine ih (I := I.drop k) ?_ ?_
      · change I.length ≤ WidthSharp.Greedy.pure w h (b-1) z + k at bound
        rw [List.length_drop]
        omega
      · rintro X ⟨hx,miss⟩
        obtain ⟨i,mi,rfl⟩ := all X hx
        have ne : i ∉ I.take k := fun m => miss ⟨i,List.mem_cons_self,m⟩
        rw [← List.take_append_drop k I] at mi
        exact ⟨i,(List.mem_append.mp mi).resolve_left ne,rfl⟩
    · refine ih (I := I.take k) (Nat.le_trans size (Nat.min_le_right ..)) ?_
      rintro X ⟨hx,i,ix,m⟩
      obtain ⟨j,_,rfl⟩ := all X hx
      rw [List.mem_singleton] at ix
      exact ⟨j,ix ▸ m,rfl⟩

theorem Joint.single_iff (hw : 1 ≤ w) : Joint w b z n 1 h ↔ n ≤ WidthSharp.Greedy.pure w h b z := by
  constructor
  · intro t
    have le := single_lower hw t (List.nodup_range (n := n)) (by
      intro i hi
      exact ⟨by simp,fun j mj => (List.mem_singleton.mp mj).symm ▸ hi,rfl,by simp⟩)
    simpa using le
  · intro le
    refine single_upper (I := List.range n) (by rwa [List.length_range]) ?_
    rintro X ⟨_,sub,len,_⟩
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨i,sub List.mem_cons_self,rfl⟩

theorem Joint.single_explicit (hw : 1 ≤ w) :
    Joint w b z n 1 h ↔ n ≤ 1+sumTo h (fun j => min w (WidthSharp.Greedy.positive (h-1-j) (b-j) z)) := by
  rw [single_iff hw,← zero_private,capacity_zero,capacity_sum (Nat.le_refl 1),Nat.add_sub_cancel]

theorem Joint.single_unrestricted (hw : 1 ≤ w) (wn : n ≤ w) :
    Joint w b z n 1 h ↔ n ≤ binomial h b z := by
  rw [single_iff hw]
  have := sandwich w h b z
  omega

theorem Joint.single_any :
    (∃ w, Joint w b z n 1 h) ↔ n ≤ binomial h b z := by
  constructor
  · rintro ⟨w,t⟩
    exact (single_unrestricted (w := w+n+1) (by omega) (by omega)).mp
      (JointTree.expand t (Nat.le_refl _) (Nat.le_refl _) (by omega))
  · exact fun bound => ⟨n+1,(single_unrestricted (by omega) (by omega)).mpr bound⟩

private theorem some_width (t : Tree b h P) : ∃ w, CappedTree w b h P := by
  induction t with
  | leaf one => exact ⟨1,.leaf one⟩
  | ask q cost small _ _ no yes =>
    obtain ⟨u,left⟩ := no
    obtain ⟨v,right⟩ := yes
    refine ⟨max q.length (max u v),.ask q (by omega) cost small ?_ ?_⟩
    · exact left.expand (Nat.le_refl _) (by omega)
    · exact right.expand (Nat.le_refl _) (by omega)

theorem Solvable.single_iff : Solvable b n 1 h ↔ n ≤ binomial h b b := by
  rw [← Joint.single_any]
  constructor
  · intro t
    obtain ⟨w,cap⟩ := some_width t
    exact ⟨w,JointTree.ofCapped cap (Nat.le_refl _)⟩
  · rintro ⟨w,t⟩
    exact t.toCapped.forget

namespace WidthSharp.Greedy

theorem words_one (t : Nat) : words t 1 = 1 := by
  change Lower.binom t 0 + 0 = 1
  simp

theorem words_two (t : Nat) : words t 2 = t+1 := by
  induction t with
  | zero => exact words_initial 1
  | succ t ih =>
    rw [words_pascal t 1,ih,words_one]

/-- At positive height the double sum reduces to two successive
initial sums of one row of Pascal's triangle. -/
theorem two_sums (h b z : Nat) :
    binomial (h+1) b z =
      2*(words (min b h) (z+2) + (h-min b h)*words (min b h) (z+1)) := by
  induction h generalizing b z with
  | zero =>
    rw [Nat.min_zero,words_initial,words_initial]
    rw [binomial_next,binomial_leaf,WidthSharp.Greedy.positive]
    split
    · omega
    · rw [binomial_leaf]
  | succ h ih =>
    cases b with
    | zero =>
      rw [Nat.zero_min,binomial_drop,words_initial,words_initial]
      omega
    | succ b =>
      cases z with
      | zero =>
        rw [binomial_stop,words_two,words_one,Nat.mul_one]
        omega
      | succ z =>
        have m : min (b+1) (h+1) = min b h + 1 := by omega
        have r : h+1 - (min b h + 1) = h-min b h := by omega
        rw [binomial_step,m,r,ih,ih,words_pascal (min b h) (z+2),
          words_pascal (min b h) (z+1),Nat.mul_add (h-min b h),
          show z+1+2 = z+2+1 by omega]
        omega

theorem unrestricted_positive (h b z : Nat) (many : h ≤ b) :
    binomial (h+1) b z = 2 * words h (z+2) := by
  rw [two_sums,Nat.min_eq_right many,Nat.sub_self,Nat.zero_mul,Nat.add_zero]

theorem unrestricted_total (h b z : Nat) (enough : b ≤ z) :
    binomial h b z = 2^(min b h)*max 1 (2*(h-b)) := by
  induction h generalizing b z with
  | zero => rw [binomial_leaf,Nat.min_zero,Nat.zero_sub]; rfl
  | succ h ih =>
    cases b with
    | zero => rw [binomial_drop,Nat.zero_min,Nat.pow_zero,Nat.one_mul,Nat.sub_zero]
    | succ b =>
      cases z with
      | zero => omega
      | succ z =>
        have m : min (b+1) (h+1) = min b h+1 := by omega
        rw [binomial_step,ih b (z+1) (by omega),ih b z (by omega),m,Nat.pow_succ,
          Nat.add_sub_add_right,Nat.mul_assoc,Nat.two_mul (max 1 (2*(h-b))),Nat.mul_add]

theorem quadratic (h b : Nat) (many : h ≤ b) :
    binomial (h+1) b 1 = h*(h+1)+2 := by
  induction h generalizing b with
  | zero =>
    rw [unrestricted_positive 0 b 1 many,words_initial]
  | succ h ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [binomial_step (h+1) b 0,ih b (by omega),binomial_stop,
        Nat.succ_mul h (h+1+1),Nat.mul_succ h (h+1)]
      omega

end WidthSharp.Greedy

theorem Solvable.single_total : Solvable b n 1 h ↔ n ≤ 2^(min b h)*max 1 (2*(h-b)) := by
  rw [single_iff,unrestricted_total h b b (Nat.le_refl _)]

theorem Joint.single_two_sums :
    (∃ w, Joint w b z n 1 (h+1)) ↔
      n ≤ 2*(words (min b h) (z+2) + (h-min b h)*words (min b h) (z+1)) := by
  rw [single_any,two_sums]

theorem Joint.single_positive :
    (∃ w, Joint w (h+1) z n 1 (h+1)) ↔ n ≤ 2 * words h (z+2) := by
  rw [single_any,unrestricted_positive h (h+1) z (Nat.le_succ _)]

theorem Joint.single_quadratic (many : h ≤ b) :
    (∃ w, Joint w b 1 n 1 (h+1)) ↔ n ≤ h*(h+1)+2 := by
  rw [single_any,quadratic h b many]

#print axioms Joint.single_iff
#print axioms Joint.single_explicit
#print axioms Joint.single_unrestricted
#print axioms Joint.single_any
#print axioms Solvable.single_iff
#print axioms Solvable.single_total
#print axioms Joint.single_two_sums
#print axioms Joint.single_positive
#print axioms Joint.single_quadratic

end HHW.Budget
