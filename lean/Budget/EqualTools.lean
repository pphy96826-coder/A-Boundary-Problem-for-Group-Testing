import Budget.EqualMove

/-!
# Elementary operations on disjoint positive sets

Both the single-item branch and the positive-pair branch below remove
one known defective. The other item of a resolved pair is retained,
with a known good padding item when the first endpoint tested good.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid avoid)
open Marked (effective sizes)

variable {a b c d h k : Nat} {U V X p q : List Nat} {R S : List (List Nat)}
  {P : List Nat → Prop}

theorem subValid (hx : Valid U d R X) (sub : U ⊆ V)
    (hit : ∀ p ∈ S, ∃ q ∈ R, q ⊆ p) : Valid V d S X := by
  refine ⟨hx.1,hx.2.1.trans sub,hx.2.2.1,?_⟩
  intro p hp
  obtain ⟨q,hq,le⟩ := hit p hp
  obtain ⟨i,ix,iq⟩ := hx.2.2.2 q hq
  exact ⟨i,ix,le iq⟩

theorem subSolve (sub : V ⊆ U) (hit : ∀ p ∈ R, ∃ q ∈ S, q ⊆ p)
    (t : Solve b h U d R) : Solve b h V d S :=
  Tree.mono t (fun _ hx => subValid hx sub hit)

theorem remap (sub : V ⊆ U) (t : Solve b h U d R) : Solve b h V d R :=
  subSolve sub (fun p hp => ⟨p,hp,List.Subset.refl _⟩) t

theorem tailValid (hx : Valid U d (p::R) X) : Valid U d R X :=
  ⟨hx.1,hx.2.1,hx.2.2.1,fun q hq => hx.2.2.2 q (.tail _ hq)⟩

theorem headValid (hx : Valid U d (p::R) X) : Touch p X :=
  hx.2.2.2 p List.mem_cons_self

theorem addValid (hx : Valid U d R X) (hit : Touch p X) : Valid U d (p::R) X := by
  refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl | mem
  · exact hit
  · exact hx.2.2.2 _ mem

theorem noValid (hx : Valid U d R X) (miss : ¬ Touch q X) : Valid (avoid U q) d R X := by
  refine ⟨hx.1,?_,hx.2.2⟩
  intro i hi
  exact List.mem_filter.mpr ⟨hx.2.1 hi,decide_eq_true (fun iq => miss ⟨i,hi,iq⟩)⟩

theorem ask_small (q : List Nat) (len : q.length ≤ 2)
    (no : Tree b h (fun X => P X ∧ ¬ Touch q X))
    (yes : Tree b h (fun X => P X ∧ Touch q X)) : Tree b (h+1) P :=
  .ask q (Nat.le_refl _) (.inl len) no yes

theorem remove (nd : U.Nodup) (hx : Valid U (d+1) R X) (ax : a ∈ X)
    (fa : a ∉ R.flatten) (good : c ∉ X.erase a) : Valid (U.erase c) d R (X.erase a) := by
  refine ⟨hx.1.erase a,?_,?_,?_⟩
  · intro i hi
    exact nd.mem_erase_iff.mpr ⟨by rintro rfl; exact good hi,hx.2.1 (List.erase_subset hi)⟩
  · rw [List.length_erase_of_mem ax,hx.2.2.1,Nat.add_sub_cancel]
  · intro p hp
    obtain ⟨i,ix,ip⟩ := hx.2.2.2 p hp
    have ne : i ≠ a := by
      rintro rfl
      exact fa (List.mem_flatten.mpr ⟨p,hp,ip⟩)
    exact ⟨i,hx.1.mem_erase_iff.mpr ⟨ne,ix⟩,ip⟩

theorem fixed (nd : U.Nodup) (free : a ∉ R.flatten)
    (t : Solve b h (U.erase a) d R) : Tree b h (fun X => Valid U (d+1) R X ∧ a ∈ X) := by
  apply restore (a := a) t
  rintro X ⟨hx,ax⟩
  exact ⟨hx.1,ax,remove nd hx ax free hx.1.not_mem_erase⟩

theorem pair (nd : U.Nodup) (fa : a ∉ R.flatten) (fc : c ∉ R.flatten)
    (t : Solve b h (U.erase a) d R) : Solve b (h+1) U (d+1) ([a,c]::R) := by
  apply ask_small [a] (by simp)
  · apply restore (a := c) t
    rintro X ⟨hx,miss⟩
    have ax : a ∉ X := fun m => miss ⟨a,m,List.mem_cons_self⟩
    have cx : c ∈ X := by
      obtain ⟨i,ix,iq⟩ := headValid hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at iq
      rcases iq with rfl | rfl
      · exact False.elim (ax ix)
      · exact ix
    exact ⟨hx.1,cx,remove nd (tailValid hx) cx fc (fun m => ax (List.erase_subset m))⟩
  · apply Tree.mono (fixed nd fa t)
    rintro X ⟨hx,i,ix,iq⟩
    exact ⟨tailValid hx,(List.mem_singleton.mp iq) ▸ ix⟩

theorem Family.restrict (w : Family U R) (nd : V.Nodup)
    (sub : R.flatten ⊆ V) : Family V R := ⟨nd,w.apart,sub,w.size⟩

theorem Family.shorter (w : Family U (p::R)) (sub : q.Sublist p)
    (two : 2 ≤ q.length) : Family U (q::R) := by
  apply w.tail.insert (w.head.sublist sub) two
    (sub.subset.trans (w.items List.mem_cons_self))
  rintro ⟨i,ir,iq⟩
  exact w.fresh (sub.subset iq) ir

theorem Family.clear (w : Family U (p :: R)) (sub : q ⊆ p) : ¬ Touch q R.flatten := by
  rintro ⟨i,ir,iq⟩
  exact w.fresh (sub iq) ir

theorem Family.erase_front (w : Family U (p::R)) (mem : a ∈ p) :
    Family (U.erase a) R := w.tail.erase (w.fresh mem)

theorem Family.lose_two (w : Family U ((a::c::p)::R)) (len : 2 ≤ p.length) :
    Family (avoid U [a,c]) (p::R) := by
  have sub : p.Sublist (a::c::p) :=
    .cons a (.cons c (.refl _))
  apply (w.shorter sub len).negative
  have nd := w.apart
  simp only [List.flatten_cons,List.cons_append,List.nodup_cons] at nd
  rintro ⟨i,ir,iq⟩
  rw [List.flatten_cons] at ir
  simp only [List.mem_cons,List.not_mem_nil,or_false] at iq
  rcases iq with rfl | rfl
  · exact nd.1 (.tail _ ir)
  · exact nd.2.1 ir

theorem effective_full (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U) :
    (effective U q).Perm q := by
  apply (List.perm_ext_iff_of_nodup (nd.sublist (List.filter_sublist ..)) nq).mpr
  intro i
  exact ⟨fun hi => effective_sub hi,fun hi => List.mem_filter.mpr ⟨sub hi,decide_eq_true hi⟩⟩

theorem avoid_len (nd : U.Nodup) (nq : q.Nodup) (sub : q ⊆ U) :
    (avoid U q).length + q.length = U.length := by
  have h := sizes U q
  rwa [(effective_full nd nq sub).length_eq] at h

theorem Family.free_len (w : Family U R) :
    (avoid U R.flatten).length + R.flatten.length = U.length :=
  avoid_len w.unique w.apart w.sub

theorem Family.free_set (w : Family U R) (space : R.flatten.length+k ≤ U.length) :
    ∃ q : List Nat, q.Nodup ∧ q ⊆ U ∧ q.length = k ∧ ¬ Touch q R.flatten := by
  let V := avoid U R.flatten
  have len : k ≤ V.length := by
    have := w.free_len
    unfold V
    omega
  have sub : V.take k ⊆ V := List.take_subset ..
  refine ⟨V.take k,(w.unique.sublist (List.filter_sublist ..)).sublist
    (List.take_sublist ..),fun _ h => (List.mem_filter.mp (sub h)).1,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left len]
  · rintro ⟨i,ir,iq⟩
    exact of_decide_eq_true (List.mem_filter.mp (sub iq)).2 ir

theorem Family.support (w : Family U R) (hx : Valid U R.length R X) : X ⊆ R.flatten := by
  induction R generalizing X with
  | nil =>
    have xz : X = [] := List.length_eq_zero_iff.mp hx.2.2.1
    simp [xz]
  | cons p R ih =>
    obtain ⟨a,ax,ap⟩ := headValid hx
    have erased := remove w.unique (tailValid hx) ax (w.fresh ap) hx.1.not_mem_erase
    have ex : Valid U R.length R (X.erase a) :=
      subValid erased List.erase_subset (fun q hq => ⟨q,hq,List.Subset.refl _⟩)
    have bound := ih w.tail ex
    intro i hi
    rw [List.flatten_cons]
    by_cases eq : i = a
    · exact List.mem_append_left _ (eq ▸ ap)
    · exact List.mem_append_right _ (bound (hx.1.mem_erase_iff.mpr ⟨eq,hi⟩))

theorem miss_head (hx : Valid U d ((a::c::p)::R) X) (miss : ¬ Touch [a,c] X) :
    Valid (avoid U [a,c]) d (p::R) X := by
  apply noValid _ miss
  apply addValid (tailValid hx)
  obtain ⟨i,ix,ip⟩ := headValid hx
  rcases List.mem_cons.mp ip with rfl | iq
  · exact False.elim (miss ⟨_,ix,List.mem_cons_self⟩)
  rcases List.mem_cons.mp iq with rfl | ir
  · exact False.elim (miss ⟨_,ix,.tail _ List.mem_cons_self⟩)
  exact ⟨i,ix,ir⟩

end HHW.Budget.Equal
