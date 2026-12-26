import Budget.EqualFamily

/-!
# Replies to small queries in the critical-budget argument

A marked pair need not be compressed immediately. Keep it marked until
a test touches it, then fix one tested endpoint defective. Otherwise
answer negatively unless this would reduce a triple to a singleton.
In the exceptional case keep the two tested items as a positive pair.
Every response reduces the total marked size by at most two.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid avoid)
open Marked (effective sizes)

variable {a b c d h n : Nat} {U V X q p : List Nat} {R S : List (List Nat)}
  {P : List Nat → Prop}

theorem ask (t : Tree b (h+1) P) :
    ∃ c q, c ≤ b ∧ (q.length ≤ 2 ∨ c < b) ∧
      Tree c h (fun X => P X ∧ ¬ Touch q X) ∧ Tree c h (fun X => P X ∧ Touch q X) := by
  cases t with
  | leaf one =>
    exact ⟨b, [], Nat.le_refl _, .inl (by simp),
      .leaf (fun X Y hx hy => one X Y hx.1 hy.1),
      .leaf (fun X Y hx hy => one X Y hx.1 hy.1)⟩
  | ask q cost small no yes => exact ⟨_,q,cost,small,no,yes⟩

theorem resolve (w : Family U R) (hp : p ∈ R) (hit : Touch q p)
    (yes : Tree b h (fun X => Valid U (d+R.length) R X ∧ Touch q X)) :
    ∃ V S, Family V S ∧ V.length+1 = U.length ∧ S.length+1 = R.length ∧
      S.flatten.length + p.length = R.flatten.length ∧ Solve b h V (d+S.length) S := by
  obtain ⟨a,ap,aq⟩ := hit
  have front := w.front hp
  have ha := w.items hp ap
  have len : (R.erase p).length+1 = R.length := (List.perm_cons_erase hp).length_eq.symm
  have sum := (List.perm_cons_erase hp).flatten.length_eq
  rw [List.flatten_cons, List.length_append] at sum
  refine ⟨U.erase a,R.erase p,front.tail.erase (front.fresh ap),
    (List.perm_cons_erase ha).length_eq.symm,len,by omega,?_⟩
  apply Contract.simulate_a (a := a) yes
  intro X hx
  have v := Lower.Pair.cons_valid hx
    (fun m => w.unique.not_mem_erase (hx.2.1 m)) List.erase_subset ha ap
  refine ⟨⟨v.1,v.2.1,by have := v.2.2.1; omega,?_⟩,Lower.Pair.touch_cons.mpr (.inl aq)⟩
  exact fun t ht => v.2.2.2 _ ((List.perm_cons_erase hp).subset ht)

theorem Family.negative (w : Family U R) (free : ¬ Touch q R.flatten) :
    Family (avoid U q) R := by
  refine ⟨w.unique.sublist (List.filter_sublist ..),w.apart,?_,w.size⟩
  intro i hi
  exact List.mem_filter.mpr ⟨w.sub hi, decide_eq_true (fun iq => free ⟨i,hi,iq⟩)⟩

theorem miss (no : Tree b h (fun X => Valid U d R X ∧ ¬ Touch q X)) :
    Solve b h (avoid U q) d R := by
  apply no.mono
  rintro X ⟨nd,sub,len,hit⟩
  refine ⟨⟨nd,fun _ hi => (List.mem_filter.mp (sub hi)).1,len,hit⟩,?_⟩
  rintro ⟨a,ax,aq⟩
  exact of_decide_eq_true (List.mem_filter.mp (sub ax)).2 aq

theorem effective_sub : effective U q ⊆ q :=
  fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2

theorem effective_le (nd : U.Nodup) (q : List Nat) : (effective U q).length ≤ q.length :=
  (nd.sublist (List.filter_sublist ..)).length_le_of_subset effective_sub

private theorem trim (w : Family U R) (safe : ∀ p ∈ R, 2 ≤ (avoid p q).length)
    (no : Tree b h (fun X => Valid U (d+R.length) R X ∧ ¬ Touch q X)) :
    ∃ S, Family (avoid U q) S ∧ S.length = R.length ∧ S.flatten = avoid R.flatten q ∧
      Solve b h (avoid U q) (d+S.length) S := by
  let S := R.map (fun p => avoid p q)
  have eq : S.flatten = avoid R.flatten q := List.filter_flatten.symm
  have len : S.length = R.length := List.length_map _
  refine ⟨S,⟨w.unique.sublist (List.filter_sublist ..),?_,?_,?_⟩,len,eq,?_⟩
  · rw [eq]
    exact w.apart.sublist (List.filter_sublist ..)
  · rw [eq]
    exact List.filter_subset _ w.sub
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact safe p hp
  · apply Tree.mono (miss no)
    rintro X ⟨nd,sub,lx,hit⟩
    refine ⟨nd,sub,lx.trans (congrArg (d+·) len),?_⟩
    intro p hp
    obtain ⟨i,ix,iq⟩ := hit (avoid p q) (List.mem_map_of_mem hp)
    exact ⟨i,ix,(List.mem_filter.mp iq).1⟩

private theorem shrink (w : Family U R) (hp : p ∈ R) (lo : 2 ≤ (effective p q).length)
    (yes : Tree b h (fun X => Valid U (d+R.length) R X ∧ Touch q X)) :
    ∃ S, Family U S ∧ S.length = R.length ∧
      S.flatten.length + (avoid p q).length = R.flatten.length ∧ Solve b h U (d+S.length) S := by
  have front := w.front hp
  have perm := List.perm_cons_erase hp
  have sub : effective p q ⊆ p := (List.filter_sublist ..).subset
  have free : ¬ Touch (effective p q) (R.erase p).flatten := by
    rintro ⟨i,ir,iq⟩
    exact front.fresh (sub iq) ir
  have fam := front.tail.insert (front.head.sublist (List.filter_sublist ..)) lo
    (sub.trans (w.items hp)) free
  have len := perm.length_eq
  refine ⟨effective p q :: R.erase p, fam, len.symm, ?_, ?_⟩
  · have sum := perm.flatten.length_eq
    rw [List.flatten_cons,List.length_append] at sum ⊢
    have := sizes p q
    omega
  · apply yes.mono
    rintro X ⟨nx,sx,lx,hit⟩
    obtain ⟨i,ix,iq⟩ := hit _ List.mem_cons_self
    refine ⟨⟨nx,sx,lx.trans (congrArg (d+·) len.symm),?_⟩,i,ix,effective_sub iq⟩
    intro l hl
    rcases List.mem_cons.mp (perm.subset hl) with rfl | hr
    · exact ⟨i,ix,sub iq⟩
    · exact hit l (.tail _ hr)

/-- A small test takes one unit of height. It lowers the number of
    labels plus the number of marks by at most two, and it lowers
    the sum of marked sizes by at most two. -/
theorem small_move (w : Family U R) (small : q.length ≤ 2)
    (no : Tree b h (fun X => Valid U (d+R.length) R X ∧ ¬ Touch q X))
    (yes : Tree b h (fun X => Valid U (d+R.length) R X ∧ Touch q X)) :
    ∃ V S, Family V S ∧ S.length ≤ R.length ∧ U.length ≤ V.length+2 ∧
      U.length+R.length ≤ V.length+S.length+2 ∧ R.flatten.length ≤ S.flatten.length+2 ∧
      Solve b h V (d+S.length) S := by
  classical
  by_cases bad : ∃ p ∈ R, (avoid p q).length < 2
  · obtain ⟨p,hp,unsafeSize⟩ := bad
    have len := w.size p hp
    have count := sizes p q
    by_cases pair : p.length = 2
    · have hit : Touch q p := by
        have pos : effective p q ≠ [] := fun e => by rw [e] at count; simp at count; omega
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ pos
        exact ⟨i,(List.mem_filter.mp hi).1,effective_sub hi⟩
      obtain ⟨V,S,f,lv,ls,sm,t⟩ := resolve w hp hit yes
      exact ⟨V,S,f,by omega,by omega,by omega,by omega,t⟩
    obtain ⟨S,f,ls,sm,t⟩ := shrink w hp (by omega : 2 ≤ (effective p q).length) yes
    exact ⟨U,S,f,by omega,by omega,by omega,by omega,t⟩
  · obtain ⟨S,f,ls,sm,t⟩ := trim w (fun p hp => Nat.le_of_not_gt (fun lt => bad ⟨p,hp,lt⟩)) no
    have ua := sizes U q
    have ub := effective_le w.unique q
    have sa := sizes R.flatten q
    have sb := effective_le w.apart q
    rw [← sm] at sa
    exact ⟨_,S,f,by omega,by omega,by omega,by omega,t⟩

end HHW.Budget.Equal
