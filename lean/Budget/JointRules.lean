import Budget.Joint
import Budget.NineProgram

/-!
# Replaying strategy programs with two pathwise counters

On the negative branch the positive counter remains untouched. Whenever
the remaining total budget already implies the bound on positive answers,
a previously certified proof is enough.
-/

namespace HHW.Budget.Joint

open HHW.Lower (Valid Touch)

open HHW.Upper (wt diff bit_diff known keep Code)
open HHW.Budget.Nine (labels candidates cost allowed)

def goal (b u d h k z w : Nat) (ps : List Nat) : Prop :=
  JointTree w k z h (candidates b u d ps)

def canAsk (b q k z w : Nat) : Bool :=
  allowed b q k w && decide (cost b q ≤ z)

variable {b u d h k z w i j q r : Nat} {ps : List Nat} {X : List Nat} {P : List Nat → Prop}

theorem expand {k' z' w' : Nat} (t : goal b u d h k z w ps) (budget : k ≤ k')
    (positive : z ≤ z') (width : w ≤ w') : goal b u d h k' z' w' ps :=
  JointTree.expand t budget positive width

/-- A subproof with sufficiently few total charges needs no new verification. -/
theorem reuse {k' w' : Nat} (t : Nine.goal b u d h k w ps)
    (budget : k ≤ k') (positive : k ≤ z) (width : w ≤ w') : goal b u d h k' z w' ps :=
  (JointTree.ofCapped t positive).expand budget (Nat.le_refl _) width

private theorem mem : i ∈ labels b q ↔ i < b ∧ q.testBit i = true := by
  simp [labels]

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

theorem of_goal (t : goal b (2^b-1) d h k z w []) : Joint w k z b d h := by
  apply JointTree.mono t
  rintro X ⟨nx,sx,lx,_⟩
  refine ⟨nx,?_,lx,by simp⟩
  intro i m
  have lt := List.mem_range.mp (sx m)
  exact mem.mpr ⟨lt,by simp [lt]⟩

theorem splitRule (q : Nat) (okTest : canAsk b q k z w = true)
    (no : goal b (diff u q) d h (k-cost b q) z w ps)
    (yes : goal b u d h (k-cost b q) (z-cost b q) w (q :: ps)) :
    goal b u d (h+1) k z w ps := by
  obtain ⟨⟨width,ok⟩,pos⟩ : (wt b q ≤ w ∧ cost b q ≤ k) ∧ cost b q ≤ z := by
    simpa only [canAsk,allowed,Bool.and_eq_true,decide_eq_true_eq] using okTest
  have small : (labels b q).length ≤ 2 ∨ k-cost b q < k ∧ z-cost b q < z := by
    rw [size]
    by_cases short : wt b q ≤ 2
    · exact .inl short
    simp [cost,short] at ok pos ⊢
    omega
  refine JointTree.ask (labels b q) (by rw [size]; exact width)
    (Nat.sub_le ..) (Nat.sub_le ..) small ?_ ?_
  · apply JointTree.mono no
    rintro X ⟨⟨nd,sx,lx,psx⟩,miss⟩
    refine ⟨nd,?_,lx,psx⟩
    intro i ix
    obtain ⟨lt,iu⟩ := mem.mp (sx ix)
    have off : q.testBit i = false := Bool.eq_false_iff.mpr
      (fun m => miss ⟨i,ix,mem.mpr ⟨lt,m⟩⟩)
    exact mem.mpr ⟨lt,by rw [bit_diff,iu,off]; rfl⟩
  · apply JointTree.mono yes
    rintro X ⟨⟨nd,sx,lx,psx⟩,hit⟩
    exact ⟨nd,sx,lx,fun p m => (List.mem_cons.mp m).elim
      (fun e => e.symm ▸ hit) (psx p)⟩

private theorem marked (ok : known u ps q = true) (hx : candidates b u d ps X) :
    ∃ i ∈ X, q.testBit i = true := by
  obtain ⟨p,hp,eq⟩ := List.any_eq_true.mp ok
  obtain ⟨i,ix,ip⟩ := hx.2.2.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  exact ⟨i,ix,by rw [← eq_of_beq eq,Nat.testBit_and,(mem.mp ip).2,(mem.mp (hx.2.1 ix)).2]; rfl⟩

private theorem remove (t : goal b (diff u (2^j)) d h k z w (keep ps r))
    (touch : r.testBit i = true)
    (spec : ∀ X, P X → candidates b u (d+1) ps X ∧ i ∈ X ∧ (i = j ∨ j ∉ X)) :
    JointTree w k z h P := by
  apply JointTree.restore (a := i) t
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
    (t : goal b (diff u (2^i)) d h k z w (keep ps (2^i))) :
    goal b u (d+1) h k z w ps := by
  apply remove (i := i) t (by simp)
  intro X hx
  obtain ⟨j,jx,eq⟩ := marked ok hx
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at eq
  exact ⟨hx,eq.symm ▸ jx,.inl rfl⟩

theorem pairRule (i j : Nat) (hw : 2 ≤ w) (ok : known u ps (2^i ||| 2^j) = true)
    (t : goal b (diff u (2^i)) d h k z w (keep ps (2^i ||| 2^j))) :
    goal b u (d+1) (h+1) k z w ps := by
  refine JointTree.ask [i] (by simp; omega) (Nat.le_refl _) (Nat.le_refl _) (.inl (by simp)) ?_ ?_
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

def safe (b w : Nat) : Code → Nat → Nat → Bool
  | .done, _, _ => true
  | .answer _, _, _ => true
  | .pin _ t, k, z => safe b w t k z
  | .pair _ _ t, k, z => safe b w t k z
  | .ask q no yes, k, z =>
    canAsk b q k z w && safe b w no (k-cost b q) z &&
      safe b w yes (k-cost b q) (z-cost b q)

def accept (b u d h k z w : Nat) (ps : List Nat) (t : Code) : Bool :=
  Upper.run b t u d h ps && safe b w t k z

theorem sound (t : Code) (hw : 2 ≤ w) (ok : accept b u d h k z w ps t = true) :
    goal b u d h k z w ps := by
  induction t generalizing u d h k z ps with
  | done =>
    exact JointTree.ofCapped (Nine.quick_sound (k := 0) hw (Bool.and_eq_true_iff.mp ok).1)
      (Nat.zero_le _) |>.expand (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)
  | answer a =>
    exact JointTree.ofCapped (Nine.answer_sound (ans := a) (k := 0)
      (Bool.and_eq_true_iff.mp ok).1) (Nat.zero_le _)
      |>.expand (Nat.zero_le _) (Nat.le_refl _) (Nat.le_refl _)
  | pin i t ih =>
    obtain ⟨valid,charge⟩ := Bool.and_eq_true_iff.mp ok
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨⟨_,cond⟩,rest⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
      exact pinRule i cond (ih (Bool.and_eq_true_iff.mpr ⟨rest,charge⟩))
  | pair i j t ih =>
    obtain ⟨valid,charge⟩ := Bool.and_eq_true_iff.mp ok
    cases d with
    | zero => contradiction
    | succ d =>
      cases h with
      | zero => contradiction
      | succ h =>
        obtain ⟨⟨_,cond⟩,rest⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
        exact pairRule i j hw cond (ih (Bool.and_eq_true_iff.mpr ⟨rest,charge⟩))
  | ask q no yes left right =>
    obtain ⟨valid,charge⟩ := Bool.and_eq_true_iff.mp ok
    cases h with
    | zero => contradiction
    | succ h =>
      obtain ⟨⟨_,l⟩,r⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
      obtain ⟨⟨guard,cl⟩,cr⟩ := Bool.and_eq_true_iff.mp charge |>.imp_left Bool.and_eq_true_iff.mp
      exact splitRule q guard
        (left (Bool.and_eq_true_iff.mpr ⟨l,cl⟩))
        (right (Bool.and_eq_true_iff.mpr ⟨r,cr⟩))

end HHW.Budget.Joint
