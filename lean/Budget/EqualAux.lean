import Budget.EqualScan

/-!
# Auxiliary branch after a negative large test

The available large-test budget is n−1, and n is the initial number of
defectives beyond the marks. Each scan with two positive pairs lowers
the current excess by one and increases the free supply by at least one.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid avoid)

variable {a d i j n r x y : Nat} {U E p X : List Nat} {R : List (List Nat)}

private theorem extras (w : Family U R) (room : R.flatten.length+2 ≤ U.length) :
    ∃ x y, x ≠ y ∧ x ∈ U ∧ y ∈ U ∧ x ∉ R.flatten ∧ y ∉ R.flatten := by
  obtain ⟨q,nd,sub,len,free⟩ := w.free_set room
  obtain ⟨x,y,rfl⟩ : ∃ x y, q = [x,y] := by
    match q with
    | [x,y] => exact ⟨x,y,rfl⟩
    | [] | [_] | _::_::_::_ => simp at len
  exact ⟨x,y,(by simpa using nd),sub List.mem_cons_self,sub (.tail _ List.mem_cons_self),
    fun m => free ⟨x,m,List.mem_cons_self⟩,fun m => free ⟨y,m,.tail _ List.mem_cons_self⟩⟩

private theorem extend_scan (w : Family U ((i::p)::R)) (lo : 2 ≤ p.length)
    (xy : x ≠ y) (xu : x ∈ U) (yu : y ∈ U)
    (fx : x ∉ ((i::p)::R).flatten) (fy : y ∉ ((i::p)::R).flatten) :
    ∃ E, Block U R i x E ∧ p ⊆ E ∧ E.length+2 ≤ 2*p.length := by
  have nd := List.nodup_cons.mp w.head
  have sub := w.items List.mem_cons_self
  have clear := w.clear (List.Subset.refl _)
  simp only [List.flatten_cons,List.mem_append,List.mem_cons,not_or] at fx fy
  by_cases even : p.length%2 = 0
  · refine ⟨p,⟨w.tail,?_,?_,?_,even⟩,List.Subset.refl _,by omega⟩
    · simp only [List.nodup_cons,List.mem_cons,not_or]
      exact ⟨⟨Ne.symm fx.1.1,nd.1⟩,fx.1.2,nd.2⟩
    · exact List.cons_subset.mpr ⟨sub List.mem_cons_self,
        List.cons_subset.mpr ⟨xu,(List.cons_subset.mp sub).2⟩⟩
    · rintro ⟨l,lr,lq⟩
      rcases List.mem_cons.mp lq with rfl | lq
      · exact clear ⟨_,lr,List.mem_cons_self⟩
      rcases List.mem_cons.mp lq with rfl | lq
      · exact fx.2 lr
      · exact clear ⟨_,lr,.tail _ lq⟩
  · refine ⟨y::p,⟨w.tail,?_,?_,?_,by rw [List.length_cons]; omega⟩,
      List.subset_cons_of_subset y (List.Subset.refl _),by rw [List.length_cons]; omega⟩
    · simp only [List.nodup_cons,List.mem_cons,not_or]
      exact ⟨⟨Ne.symm fx.1.1,Ne.symm fy.1.1,nd.1⟩,⟨xy,fx.1.2⟩,fy.1.2,nd.2⟩
    · exact List.cons_subset.mpr ⟨sub List.mem_cons_self,
        List.cons_subset.mpr ⟨xu,List.cons_subset.mpr ⟨yu,(List.cons_subset.mp sub).2⟩⟩⟩
    · rintro ⟨l,lr,lq⟩
      rcases List.mem_cons.mp lq with rfl | lq
      · exact clear ⟨_,lr,List.mem_cons_self⟩
      rcases List.mem_cons.mp lq with rfl | lq
      · exact fx.2 lr
      rcases List.mem_cons.mp lq with rfl | lq
      · exact fy.2 lr
      · exact clear ⟨_,lr,.tail _ lq⟩

private theorem mixed_no (w : Family U ((i::p)::R)) (lo : 2 ≤ p.length)
    (xu : x ∈ U) (fx : x ∉ ((i::p)::R).flatten) :
    Family (avoid U [i,x]) (p::R) ∧ (avoid U [i,x]).length+2 = U.length := by
  have nd := w.apart
  simp only [List.flatten_cons,List.cons_append,List.nodup_cons] at nd
  simp only [List.flatten_cons,List.cons_append,List.mem_cons,not_or] at fx
  have iu := w.items List.mem_cons_self List.mem_cons_self
  have sub : [i,x] ⊆ U := List.cons_subset.mpr ⟨iu,List.cons_subset.mpr ⟨xu,List.nil_subset _⟩⟩
  refine ⟨?_,avoid_len w.unique (by simp [Ne.symm fx.1] : [i,x].Nodup) sub⟩
  apply (w.shorter (.cons i (.refl p)) lo).negative
  rintro ⟨l,lr,lq⟩
  rw [List.flatten_cons] at lr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at lq
  rcases lq with rfl | rfl
  · exact nd.1 lr
  · exact fx.2 lr

private theorem mixed_no_valid (hx : Valid U d ((i::p)::R) X) (miss : ¬ Touch [i,x] X) :
    Valid (avoid U [i,x]) d (p::R) X := by
  have ix : i ∉ X := fun m => miss ⟨i,m,List.mem_cons_self⟩
  exact noValid (addValid (tailValid hx)
    ((Lower.Pair.cons_touch.mp (headValid hx)).resolve_left ix)) miss

private theorem finish_pair (w : Family U ([i,j]::R)) (next : Continue n a R)
    (cnt : d+r = n) (space : 2*R.flatten.length+a+r+1 ≤ U.length+3*R.length) :
    Work n d r U ([i,j]::R) := by
  have nd := w.unique
  have iu := w.items List.mem_cons_self List.mem_cons_self
  have len := List.length_erase_of_mem iu
  have pos := List.length_pos_of_mem iu
  have fi := w.fresh (a := i) List.mem_cons_self
  have fj := w.fresh (a := j) (.tail _ List.mem_cons_self)
  obtain ⟨t,s,le⟩ := next cnt (w.tail.erase fi) (by omega)
  refine ⟨t+1, ?_,by rw [List.length_cons]; omega⟩
  rw [List.length_cons,←Nat.add_assoc d]
  exact pair nd fi fj s

/-- The auxiliary recursion only uses an unmarked continuation and a
    lower bound on the initial free supply. -/
structure Ready (n a : Nat) : Prop where
  supply : n+gamma n+2 ≤ a
  final : ∀ {U : List Nat} {d r : Nat}, d+r = n → U.Nodup → a+r ≤ U.length →
    Fits (n-1) (gamma n+2*r+2) (U.length+3*d) (Valid U d [])

theorem ready_of_reserve (hn : 1 ≤ n) (res : Reserve n a) : Ready n a :=
  ⟨res.1,fun cnt nd space => plain_finish hn cnt res nd space⟩

/-- Processing the active marks requires only singleton and pair queries.
    Large tests may still be used at the unmarked terminal problem. -/
theorem continuation (reserve : Ready n a) (lo : ∀ p ∈ R, 3 ≤ p.length) :
    Continue n a R := by
  induction sz : R.flatten.length using Nat.strongRecOn generalizing R with
  | ind m ih =>
    subst m
    intro U d r cnt w space
    have large := sum_low lo
    have supply := reserve.supply
    by_cases dz : d = 0
    · subst d
      obtain ⟨t,s,lim⟩ := rough_finish (b := n-1) w
      rw [Work,Nat.zero_add]
      exact ⟨t,s,by omega⟩
    cases R with
    | nil =>
      simp only [List.flatten_nil,List.length_nil] at space
      exact reserve.final cnt w.unique (by omega)
    | cons head R =>
      have len := lo head List.mem_cons_self
      obtain ⟨i,p,rfl⟩ : ∃ i p, head = i::p := by
        cases head with
        | nil => simp at len
        | cons i p => exact ⟨i,p,rfl⟩
      have lp : 2 ≤ p.length := by rw [List.length_cons] at len; omega
      have next : Continue n a R := ih R.flatten.length
        (by rw [List.flatten_cons,List.length_append]; omega)
        (fun l hl => lo l (.tail _ hl)) rfl
      obtain ⟨x,y,xy,xu,yu,fx,fy⟩ := extras w (by omega)
      obtain ⟨E,block,sub,le⟩ := extend_scan w lp xy xu yu fx fy
      rw [List.flatten_cons,List.length_append,List.length_cons,List.length_cons] at space
      unfold Work
      rw [List.length_cons,←Nat.add_assoc d]
      apply Fits.small [i,x] (by simp)
      · obtain ⟨w',lv⟩ := mixed_no w lp xu fx
        have after : Work n d r (avoid U [i,x]) (p::R) := by
          by_cases long : 3 ≤ p.length
          · have tail : ∀ q ∈ p::R, 3 ≤ q.length := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | prev
              · exact long
              · exact lo q (.tail _ prev)
            have later : Continue n a (p::R) := ih (p::R).flatten.length
              (by simp only [List.flatten_cons,List.length_append,List.length_cons]; omega)
              tail rfl
            exact later cnt w' (by rw [List.flatten_cons,List.length_append,List.length_cons]; omega)
          obtain ⟨j,k,rfl⟩ : ∃ j k, p = [j,k] := by
            match p with
            | [j,k] => exact ⟨j,k,rfl⟩
            | [] | [_] | _::_::_::_ => simp at lp long
          apply finish_pair w' next cnt
          simp only [List.length_cons,List.length_nil] at space
          omega
        unfold Work at after
        rw [List.length_cons,←Nat.add_assoc d] at after
        exact (Fits.adjust after (by omega)).mono (fun _ hx => mixed_no_valid hx.1 hx.2)
      · have branch := scan block next cnt (by omega) (by omega)
        apply branch.mono
        rintro X ⟨hx,hit⟩
        refine ⟨tailValid hx,hit,?_⟩
        obtain ⟨l,lx,lp⟩ := headValid hx
        exact ⟨l,lx,(List.cons_subset.mpr ⟨List.mem_cons_self,
          List.subset_cons_of_subset i sub⟩ : i::p ⊆ i::E) lp⟩

/-- The advertised bound on the negative branch. -/
theorem auxiliary (reserve : Ready d a) (w : Family U R)
    (lo : ∀ p ∈ R, 3 ≤ p.length)
    (space : 2*R.flatten.length + a ≤ U.length + 3*R.length) :
    Fits (d-1) (gamma d+2) (U.length+R.length+3*d) (Valid U (d+R.length) R) := by
  have s := continuation reserve lo (r := 0) (d := d) (by omega) w (by omega)
  simpa [Work] using s

end HHW.Budget.Equal
