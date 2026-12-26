import Budget.EqualFamily
import Budget.Upper
import Budget.NineCap
import Upper.Program

/-!
# Budget-aware replay of local strategy certificates

The same checked mask programs as in the unrestricted upper bound carry
a second invariant. Each explicit test with more than two in-range bits
uses one unit of the pathwise allowance. The terminal estimates use no
such test. State zeroes and known defects can be deleted at no extra cost.
-/

namespace HHW.Budget.Nine

open HHW.Lower (Valid Touch)
open HHW.Upper (wt diff bit_diff known keep)

def labels (b q : Nat) : List Nat := (List.range b).filter q.testBit

def candidates (b u d : Nat) (ps : List Nat) : List Nat → Prop :=
  Valid (labels b u) d (ps.map (labels b))

def goal (b u d h k w : Nat) (ps : List Nat) : Prop := CappedTree w k h (candidates b u d ps)

def cost (b q : Nat) : Nat := if wt b q ≤ 2 then 0 else 1

def allowed (b q k w : Nat) : Bool := decide (wt b q ≤ w) && decide (cost b q ≤ k)

variable {b u d h k w i j q r : Nat} {ps : List Nat} {X : List Nat} {P : List Nat → Prop}

/-- Reuse a certified subprogram under weaker resource limits. -/
theorem expand {k' w' : Nat} (t : goal b u d h k w ps) (budget : k ≤ k')
    (width : w ≤ w') : goal b u d h k' w' ps :=
  CappedTree.expand t budget width

private theorem mem : i ∈ labels b q ↔ i < b ∧ q.testBit i = true := by
  simp [labels]

private theorem nodup : (labels b u).Nodup :=
  List.nodup_range.sublist (List.filter_sublist ..)

private theorem size (b q : Nat) : (labels b q).length = wt b q := by
  induction b generalizing q with
  | zero => rfl
  | succ b ih =>
    have tail : q.testBit ∘ Nat.succ = (q / 2).testBit :=
      funext (fun i => Nat.testBit_succ q i)
    have low : q % 2 = (q.testBit 0).toNat := by
      rw [Nat.toNat_testBit,Nat.pow_zero,Nat.div_one]
    unfold labels at ih ⊢
    rw [List.range_succ_eq_map,List.filter_cons,List.filter_map,tail,wt,low]
    cases q.testBit 0 <;> simp [ih,Nat.add_comm]

theorem of_goal (t : goal b (2^b-1) d h k w []) : Capped w k b d h := by
  apply CappedTree.mono t
  rintro X ⟨nx,sx,lx,_⟩
  refine ⟨nx,?_,lx,by simp⟩
  intro i m
  have lt := List.mem_range.mp (sx m)
  exact mem.mpr ⟨lt,by simp [lt]⟩

theorem quick_sound (hw : 2 ≤ w) (ok : Upper.quick b u d h = true) : goal b u d h k w ps := by
  simp only [Upper.quick,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have up : Solvable 0 (labels b u).length d h := by
    rw [size]
    by_cases none : d = 0
    · subst d
      exact emptyBad _ _ _
    by_cases small : wt b u ≤ h+1
    · exact (individual _ _ _).lift (by omega)
    have dn : d < wt b u := by omega
    exact ((last_one 0).upper (by decide) (by omega : 1 ≤ d) dn).lift (by omega)
  have t := (Equal.full_iff nodup).mpr up
  exact CappedTree.mono (CappedTree.pair_only hw t) (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1,by simp⟩)

/-- A mask for converting the uniqueness test to a statement about lists. -/
private def pack : List Nat → Nat
  | [] => 0
  | a :: xs => 2^a ||| pack xs

private theorem bit (X : List Nat) (i : Nat) : (pack X).testBit i = true ↔ i ∈ X := by
  induction X with
  | nil => simp [pack]
  | cons a X ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := a)]

private theorem bound (sub : X ⊆ labels b u) : pack X < 2^b := by
  induction X with
  | nil => exact Nat.two_pow_pos _
  | cons a X ih =>
    obtain ⟨ma,sx⟩ := List.cons_subset.mp sub
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) (mem.mp ma).1) (ih sx)

private theorem as_mask (hx : candidates b u d ps X) : Upper.legal b u d ps (pack X) := by
  obtain ⟨nd,sx,lx,all⟩ := hx
  refine ⟨bound sx, Upper.sub_bits.mpr ?_, ?_, ?_⟩
  · intro i hi
    exact (mem.mp (sx ((bit X i).mp hi))).2
  · have perm : X.Perm (labels b (pack X)) := by
      apply (List.perm_ext_iff_of_nodup nd nodup).mpr
      intro i
      rw [mem,bit]
      exact ⟨fun m => ⟨(mem.mp (sx m)).1,m⟩,And.right⟩
    exact (size _ _).symm.trans (perm.length_eq.symm.trans lx)
  · intro p hp
    obtain ⟨i,ix,ip⟩ := all _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    apply bne_iff_ne.mpr
    intro eq
    have v := congrArg (fun z : Nat => z.testBit i) eq
    simp [(mem.mp ip).2,(bit X i).mpr ix] at v

theorem answer_sound {ans : Nat} (ok : Upper.unique b u d ps ans = true) :
    goal b u d h k w ps := by
  have t : Can 0 _ := Upper.unique_sound (h := 0) ok
  cases t with
  | leaf one =>
    apply CappedTree.leaf
    intro X Y hx hy
    have eq := one _ _ (as_mask hx) (as_mask hy)
    apply (List.perm_ext_iff_of_nodup hx.1 hy.1).mpr
    intro i
    rw [← bit,← bit,eq]

theorem splitRule (q : Nat) (okTest : allowed b q k w = true)
    (no : goal b (diff u q) d h (k-cost b q) w ps)
    (yes : goal b u d h (k-cost b q) w (q :: ps)) : goal b u d (h+1) k w ps := by
  obtain ⟨width,ok⟩ : wt b q ≤ w ∧ cost b q ≤ k := by simpa [allowed] using okTest
  have small : (labels b q).length ≤ 2 ∨ k-cost b q < k := by
    rw [size]
    unfold cost at *
    split at ok <;> split <;> omega
  refine CappedTree.ask (labels b q) (by rw [size]; exact width) (Nat.sub_le ..) small ?_ ?_
  · apply CappedTree.mono no
    rintro X ⟨⟨nd,sx,lx,psx⟩,miss⟩
    refine ⟨nd,?_,lx,psx⟩
    intro i ix
    obtain ⟨lt,iu⟩ := mem.mp (sx ix)
    have off : q.testBit i = false := Bool.eq_false_iff.mpr
      (fun m => miss ⟨i,ix,mem.mpr ⟨lt,m⟩⟩)
    exact mem.mpr ⟨lt,by rw [bit_diff,iu,off]; rfl⟩
  · apply CappedTree.mono yes
    rintro X ⟨⟨nd,sx,lx,psx⟩,hit⟩
    exact ⟨nd,sx,lx,fun p m => (List.mem_cons.mp m).elim
      (fun e => e.symm ▸ hit) (psx p)⟩

private theorem marked (ok : known u ps q = true) (hx : candidates b u d ps X) :
    ∃ i ∈ X, q.testBit i = true := by
  obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp ok
  obtain ⟨i,ix,ip⟩ := hx.2.2.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact ⟨i,ix,by rw [← eq_of_beq eq,Nat.testBit_and,(mem.mp ip).2,(mem.mp (hx.2.1 ix)).2]; rfl⟩

private theorem remove (t : goal b (diff u (2^j)) d h k w (keep ps r))
    (touch : r.testBit i = true)
    (spec : ∀ X, P X → candidates b u (d+1) ps X ∧ i ∈ X ∧ (i = j ∨ j ∉ X)) :
    CappedTree w k h P := by
  apply CappedTree.restore (a := i) t
  intro X hx
  obtain ⟨⟨nd,sx,lx,px⟩,ix,away⟩ := spec X hx
  refine ⟨nd,ix,nd.erase i,?_,?_,?_⟩
  · intro z m
    obtain ⟨ne,zx⟩ := nd.mem_erase_iff.mp m
    have jz : j ≠ z := by
      intro eq
      subst z
      exact away.elim (fun same => ne same.symm) (fun miss => miss zx)
    obtain ⟨lt,zu⟩ := mem.mp (sx zx)
    exact mem.mpr ⟨lt,by simp [zu,jz]⟩
  · rw [List.length_erase_of_mem ix,lx,Nat.add_sub_cancel]
  · intro p m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    obtain ⟨qp,off⟩ := List.mem_filter.mp hq
    obtain ⟨z,zx,zq⟩ := px _ (List.mem_map.mpr ⟨q,qp,rfl⟩)
    refine ⟨z,nd.mem_erase_iff.mpr ⟨?_,zx⟩,zq⟩
    rintro rfl
    have e := congrArg (fun a : Nat => a.testBit z) (eq_of_beq off)
    simp [touch,(mem.mp zq).2] at e

theorem pinRule (i : Nat) (ok : known u ps (2^i) = true)
    (t : goal b (diff u (2^i)) d h k w (keep ps (2^i))) :
    goal b u (d+1) h k w ps := by
  apply remove (i := i) t (by simp)
  intro X hx
  obtain ⟨j,jx,eq⟩ := marked ok hx
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at eq
  exact ⟨hx,eq.symm ▸ jx,.inl rfl⟩

theorem pairRule (i j : Nat) (hw : 2 ≤ w) (ok : known u ps (2^i ||| 2^j) = true)
    (t : goal b (diff u (2^i)) d h k w (keep ps (2^i ||| 2^j))) :
    goal b u (d+1) (h+1) k w ps := by
  refine CappedTree.ask [i] (by simp; omega) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply remove (i := j) t (by simp)
    rintro X ⟨hx,miss⟩
    have absent : i ∉ X := fun m => miss ⟨i,m,List.mem_cons_self⟩
    obtain ⟨z,zx,eq⟩ := marked ok hx
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at eq
    have jz := eq.resolve_left (fun e => absent (e.symm ▸ zx))
    exact ⟨hx,jz.symm ▸ zx,.inr absent⟩
  · apply remove (i := i) t (by simp)
    rintro X ⟨hx,z,zx,zi⟩
    exact ⟨hx,(List.mem_singleton.mp zi) ▸ zx,.inl rfl⟩

end HHW.Budget.Nine
