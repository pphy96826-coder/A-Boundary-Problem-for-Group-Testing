import Budget.EqualLower
import Budget.EqualFinish

/-!
# Discarding a group and paying for one fewer large test

The grouping lemma asks disjoint pools of size p until a negative answer
or until one pool per defective has returned positive. Either outcome
certifies that p specific items can be removed as good.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid avoid)

variable {a b c d h j k m n p r : Nat} {U : List Nat} {R : List (List Nat)}
  {P Q : List Nat → Prop}

theorem grouped (w : Family U R) (lo : 2 ≤ p)
    (space : R.flatten.length + (d+1)*p ≤ U.length)
    (base : Solvable 0 (U.length-p) (d+R.length) h) :
    Solve d (h+d) U (d+R.length) R := by
  induction d generalizing R with
  | zero =>
    obtain ⟨q,nd,sub,len,free⟩ := w.free_set (k := p) (by simpa using space)
    have size := avoid_len w.unique nd sub
    have eq : U.length-p = (avoid U q).length := by omega
    rw [eq,Nat.zero_add] at base
    have plain := (full_iff (w.unique.sublist (List.filter_sublist ..) :
      (avoid U q).Nodup)).mpr base
    rw [Nat.zero_add]
    apply Tree.mono plain
    intro X hx
    have miss : ¬ Touch q X := by
      rintro ⟨i,ix,iq⟩
      exact free ⟨i,w.support hx ix,iq⟩
    have v := noValid hx miss
    exact ⟨v.1,v.2.1,v.2.2.1,by simp⟩
  | succ d ih =>
    rw [Nat.succ_mul (d+1) p] at space
    obtain ⟨q,nd,sub,len,free⟩ := w.free_set (k := p) (by omega)
    have size := avoid_len w.unique nd sub
    refine Tree.ask q (Nat.le_succ d) (.inr (Nat.lt_succ_self _)) ?_ ?_
    · have eq : U.length-p = (avoid U q).length := by omega
      rw [eq] at base
      have plain := (full_iff (w.unique.sublist (List.filter_sublist ..) :
        (avoid U q).Nodup)).mpr base
      apply Tree.weaken _ (Nat.zero_le _)
      apply Tree.lift _ (by omega : h ≤ h+d)
      apply Tree.mono plain
      rintro X ⟨hx,miss⟩
      have v := noValid hx miss
      exact ⟨v.1,v.2.1,v.2.2.1,by simp⟩
    · have next := w.insert nd (by omega) sub free
      have eq : d+(q::R).length = d+1+R.length := by rw [List.length_cons]; omega
      have s := ih next (by rw [List.flatten_cons,List.length_append]; omega) (eq ▸ base)
      rw [eq] at s
      apply Tree.mono s
      exact fun _ hx => addValid hx.1 hx.2

/-- A doubled height inequality avoids rounding in the auxiliary recursion. -/
def Fits (b a c : Nat) (P : List Nat → Prop) : Prop :=
  ∃ h, Tree b h P ∧ 2*h+a ≤ c

theorem Fits.mono (t : Fits b a c P) (sub : ∀ X, Q X → P X) : Fits b a c Q := by
  obtain ⟨h,s,le⟩ := t
  exact ⟨h,s.mono sub,le⟩

theorem Fits.adjust (t : Fits b a c P) (le : j+c ≤ k+a) : Fits b j k P := by
  obtain ⟨h,s,limit⟩ := t
  exact ⟨h,s,by omega⟩

theorem Fits.small (q : List Nat) (len : q.length ≤ 2)
    (no : Fits b (a+2) c (fun X => P X ∧ ¬ Touch q X))
    (yes : Fits b (a+2) c (fun X => P X ∧ Touch q X)) : Fits b a c P := by
  obtain ⟨hn,tn,ln⟩ := no
  obtain ⟨hy,ty,ly⟩ := yes
  exact ⟨max hn hy+1,ask_small q len (tn.lift (Nat.le_max_left ..))
    (ty.lift (Nat.le_max_right ..)),by omega⟩

/-- Sufficient initial supply for the branch following a negative large
    test. A positive scan event supplies one additional free item. -/
def Reserve (n a : Nat) : Prop :=
  n+gamma n+2 ≤ a ∧ n*(2*n+gamma n) ≤ a+1

theorem available (hn : 1 ≤ n) : Reserve n (if n = 1 then 3 else n*(2*n+gamma n)-1) := by
  unfold Reserve
  have := gamma_le_eta hn
  split
  · subst n
    simp only [Nat.one_mul]
    omega
  · have le := Nat.mul_le_mul_right (2*n+gamma n) (by omega : 2 ≤ n)
    omega

/-- Once the marks have been consumed, either the smaller-budget exact
    formula or the disjoint-groups construction suffices. -/
theorem plain_finish (hn : 1 ≤ n) (cnt : d+r = n) (reserve : Reserve n a)
    (nd : U.Nodup) (space : a+r ≤ U.length) :
    Fits (n-1) (gamma n+2*r+2) (U.length+3*d) (Valid U d []) := by
  obtain ⟨base,groups⟩ := reserve
  by_cases empty : d = 0
  · subst d
    exact ⟨0,(full_iff nd).mpr (emptyBad _ _ _),by omega⟩
  by_cases clean : r = 0
  · have eq : d = n := by omega
    subst d
    obtain ⟨m,t⟩ := exists_last (n-1) n hn
    have s := t.upper hn (Nat.le_refl _) (by omega : n < U.length)
    rw [← gamma_eq t] at s
    exact ⟨_,(full_iff nd).mpr s,by omega⟩
  let p := 2*n+gamma n
  have lp : 2 ≤ p := by unfold p; omega
  have room : (d+1)*p ≤ U.length := by
    have le := Nat.mul_le_mul_right p (by omega : d+1 ≤ n)
    unfold p at *
    omega
  have dn : d < U.length-p := by
    rw [Nat.succ_mul] at room
    have := Nat.mul_le_mul_left d lp
    omega
  have w : Family U [] := ⟨nd,by simp,by simp,by simp⟩
  have pair := pair_upper 0 (by omega) dn
  have t := grouped (p := p) (d := d) w lp (by simpa using room) pair
  refine ⟨_, Tree.weaken t (by omega : d ≤ n-1), ?_⟩
  unfold p
  omega

theorem sum_low (lo : ∀ p ∈ R, k ≤ p.length) : k*R.length ≤ R.flatten.length := by
  induction R with
  | nil => simp
  | cons p R ih =>
    have l := lo p List.mem_cons_self
    have prev := ih (fun p hp => lo p (.tail _ hp))
    rw [List.length_cons,Nat.mul_succ,List.flatten_cons,List.length_append]
    omega

theorem sum_high (hi : ∀ p ∈ R, p.length ≤ k) : R.flatten.length ≤ k*R.length := by
  induction R with
  | nil => simp
  | cons p R ih =>
    have l := hi p List.mem_cons_self
    have prev := ih (fun p hp => hi p (.tail _ hp))
    rw [List.length_cons,Nat.mul_succ,List.flatten_cons,List.length_append]
    omega

end HHW.Budget.Equal
