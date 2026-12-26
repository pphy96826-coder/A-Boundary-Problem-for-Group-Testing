import Budget.EqualGroups

/-!
# A positive mixed test followed by a scan

Test a marked label i with a free label x. Following a positive answer,
the other labels of the mark are scanned in pairs, with one extra free
label for parity when necessary. If the scan is all negative, i is
defective. A second positive pair instead resolves two defectives and
lowers the excess count by one.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid avoid)

variable {a d i j k n r x : Nat} {U X E : List Nat} {R : List (List Nat)}

def Work (n d r : Nat) (U : List Nat) (R : List (List Nat)) : Prop :=
  Fits (n-1) (gamma n+2*r+2) (U.length+R.length+3*d) (Valid U (d+R.length) R)

def Continue (n a : Nat) (R : List (List Nat)) : Prop :=
  ∀ {U : List Nat} {d r : Nat}, d+r = n → Family U R →
    2*R.flatten.length+a+r ≤ U.length+3*R.length → Work n d r U R

structure Block (U : List Nat) (R : List (List Nat)) (i x : Nat) (E : List Nat) : Prop where
  well : Family U R
  unique : (i::x::E).Nodup
  sub : (i::x::E) ⊆ U
  clean : ¬ Touch (i::x::E) R.flatten
  even : E.length%2 = 0

theorem Block.free (p : Block U R i x E) {l : Nat} (mem : l ∈ i::x::E) : l ∉ R.flatten :=
  fun m => p.clean ⟨l,m,mem⟩

private theorem Block.step (p : Block U R i x (j::k::E)) :
    Block (avoid U [j,k]) R i x E ∧ (avoid U [j,k]).length+2 = U.length := by
  have nd := p.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have sub : [j,k] ⊆ i::x::j::k::E := by simp [List.cons_subset]
  have rest : i::x::E ⊆ i::x::j::k::E := by
    intro l hl
    simp only [List.mem_cons] at hl ⊢
    rcases hl with rfl | rfl | m <;> simp [*]
  have apart : ¬ Touch [j,k] R.flatten := by
    rintro ⟨l,lr,lp⟩
    exact p.clean ⟨l,lr,sub lp⟩
  have disjoint : ¬ Touch [j,k] (i::x::E) := by
    rintro ⟨l,lr,lq⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at lr lq
    rcases lq with rfl | rfl
    · exact lr.elim (Ne.symm nd.1.2.1) (fun h => h.elim (Ne.symm nd.2.1.1) nd.2.2.1.2)
    · exact lr.elim (Ne.symm nd.1.2.2.1) (fun h => h.elim (Ne.symm nd.2.1.2.1) nd.2.2.2.1)
  refine ⟨⟨p.well.negative apart,?_,?_,?_,?_⟩,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨nd.1.1,nd.1.2.2.2⟩,nd.2.1.2.2,nd.2.2.2.2⟩
  · intro l hl
    exact List.mem_filter.mpr ⟨p.sub (rest hl),decide_eq_true (fun m => disjoint ⟨l,hl,m⟩)⟩
  · rintro ⟨l,lr,lp⟩
    exact p.clean ⟨l,lr,rest lp⟩
  · have ev := p.even
    simp only [List.length_cons] at ev
    omega
  · have nq : [j,k].Nodup := by simp [nd.2.2.1.1]
    exact avoid_len p.well.unique nq (sub.trans p.sub)

def Pending (U : List Nat) (R : List (List Nat)) (d i x : Nat) (E X : List Nat) : Prop :=
  Valid U (d+R.length+1) R X ∧ Touch [i,x] X ∧ Touch (i::E) X

private theorem pending_no (old : Pending U R d i x (j::k::E) X) (miss : ¬ Touch [j,k] X) :
    Pending (avoid U [j,k]) R d i x E X := by
  refine ⟨noValid old.1 miss,old.2.1,?_⟩
  rcases Lower.Pair.cons_touch.mp old.2.2 with hi | hit
  · exact Lower.Pair.cons_touch.mpr (.inl hi)
  rcases Lower.Pair.cons_touch.mp hit with hj | hit
  · exact False.elim (miss ⟨j,hj,List.mem_cons_self⟩)
  rcases Lower.Pair.cons_touch.mp hit with hk | hit
  · exact False.elim (miss ⟨k,hk,.tail _ List.mem_cons_self⟩)
  exact Lower.Pair.cons_touch.mpr (.inr hit)

private theorem double (p : Block U R i x (j::k::E)) (next : Continue n a R)
    (cnt : d+r = n) (hd : 1 ≤ d)
    (space : 2*R.flatten.length+a+r+1+(j::k::E).length ≤ U.length+3*R.length) :
    Fits (n-1) (gamma n+2*r+2+2+2) (U.length+(R.length+1)+3*d)
      (fun X => Pending U R d i x (j::k::E) X ∧ Touch [j,k] X) := by
  have nd := p.unique
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have fi := p.free (l := i) List.mem_cons_self
  have fx := p.free (l := x) (.tail _ List.mem_cons_self)
  have fj := p.free (l := j) (.tail _ (.tail _ List.mem_cons_self))
  have fk := p.free (l := k) (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  have iu := p.sub List.mem_cons_self
  have ju := p.sub (.tail _ (.tail _ List.mem_cons_self))
  have ju' : j ∈ U.erase i := p.well.unique.mem_erase_iff.mpr ⟨Ne.symm nd.1.2.1,ju⟩
  have len : ((U.erase i).erase j).length+2 = U.length := by
    rw [List.length_erase_of_mem ju',List.length_erase_of_mem iu]
    have := List.length_pos_of_mem ju'
    rw [List.length_erase_of_mem iu] at this
    omega
  rw [List.length_cons,List.length_cons] at space
  obtain ⟨t,s,limit⟩ := next (d := d-1) (r := r+1) (by omega)
    ((p.well.erase fi).erase fj) (by omega)
  have first := pair (p.well.unique.erase i) fj fk (d := d-1+R.length) s
  have fi' : i ∉ ([j,k]::R).flatten := by
    simp [nd.1.2.1,nd.1.2.2.1,fi]
  have fx' : x ∉ ([j,k]::R).flatten := by
    simp [nd.2.1.1,nd.2.1.2.1,fx]
  have both := pair p.well.unique fi' fx' first
  rw [show d-1+R.length+1 = d+R.length by omega] at both
  refine ⟨t+1+1, Tree.mono both ?_, by omega⟩
  rintro X ⟨old,hit⟩
  exact addValid (addValid old.1 hit) old.2.1

theorem scan (p : Block U R i x E) (next : Continue n a R)
    (cnt : d+r = n) (hd : 1 ≤ d)
    (space : 2*R.flatten.length+a+r+1+E.length ≤ U.length+3*R.length) :
    Fits (n-1) (gamma n+2*r+2+2) (U.length+(R.length+1)+3*d) (Pending U R d i x E) := by
  induction size : E.length using Nat.strongRecOn generalizing U E with
  | ind m ih =>
    subst m
    match E with
    | [] =>
      have fi := p.free (l := i) List.mem_cons_self
      have iu := p.sub List.mem_cons_self
      have len := List.length_erase_of_mem iu
      have pos := List.length_pos_of_mem iu
      rw [List.length_nil] at space
      obtain ⟨t,s,limit⟩ := next cnt (p.well.erase fi) (by omega)
      refine ⟨t,Tree.mono (fixed p.well.unique fi s) ?_,by omega⟩
      intro X old
      obtain ⟨j,jx,jp⟩ := old.2.2
      exact ⟨old.1,(List.mem_singleton.mp jp) ▸ jx⟩
    | [j] => have ev := p.even; simp at ev
    | j::k::E =>
      apply Fits.small [j,k] (by simp)
      · obtain ⟨p',len⟩ := p.step
        rw [List.length_cons,List.length_cons] at space
        have after := ih E.length (by simp; omega) p' (by omega) rfl
        exact (Fits.adjust after (by omega)).mono (fun _ hx => pending_no hx.1 hx.2)
      · exact double p next cnt hd space

end HHW.Budget.Equal
