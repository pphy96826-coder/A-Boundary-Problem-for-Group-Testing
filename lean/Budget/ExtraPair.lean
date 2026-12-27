import Budget.ExtraLast

/-!
# Responses resolving a tested pair after the final large test
-/

namespace HHW.Budget.Extra

open Equal
open Lower (Touch Valid avoid)

variable {a b c d h l : Nat} {U X p q : List Nat} {R S : List (List Nat)}

theorem reorder (hx : Valid U d R X) (e : R.Perm S) : Valid U d S X :=
  subValid hx (List.Subset.refl _) (fun p hp => ⟨p,e.symm.subset hp,List.Subset.refl _⟩)

theorem swap (hx : Valid U d (p::q::R) X) : Valid U d (q::p::R) X :=
  reorder hx (.swap _ _ _)

theorem miss_two (hx : Valid U d ((a::b::p)::R) X) (miss : ¬Touch [a,b] X) :
    Valid U d (p::R) X :=
  subValid (miss_head hx miss) (List.filter_sublist ..).subset
    (fun p hp => ⟨p,hp,List.Subset.refl _⟩)

theorem lose_two (w : Family U ((a::b::p)::R)) (size : 2 ≤ p.length) :
    Family U (p::R) := w.shorter (.cons a (.cons b (.refl _))) size

theorem miss_one (hx : Valid U d ((a::p)::R) X) (miss : a ∉ X) :
    Valid U d (p::R) X :=
  addValid (tailValid hx) ((Lower.Pair.cons_touch.mp (headValid hx)).resolve_left miss)

theorem lose_one (w : Family U ((a::p)::R)) (size : 2 ≤ p.length) :
    Family U (p::R) := w.shorter (.cons a (.refl _)) size

theorem final_pair (w : Family U (p::R)) (sub : [a,b] ⊆ p)
    (lo : ∀ r ∈ R, 4 ≤ r.length) (room : R.flatten.length+2 ≤ 2*h) :
    Tree 0 h (fun X => Valid U (p::R).length (p::R) X ∧ Touch [a,b] X) := by
  have t := sharp_finish (b := 0) w.tail lo
  have both := pair w.unique (w.fresh (sub List.mem_cons_self))
    (w.fresh (sub (.tail _ List.mem_cons_self))) (remap List.erase_subset t)
  exact Tree.mono (Tree.lift both (by omega)) (fun _ hx => addValid (tailValid hx.1) hx.2)

theorem mixed (w : Family U ((a::b::p)::(c::q)::R))
    (lo : ∀ r ∈ R, 4 ≤ r.length) (size : 4 ≤ l)
    (long : l+6 ≤ (a::b::p).length) (short : l+2 ≤ (c::q).length)
    (room : ((a::b::p)::(c::q)::R).flatten.length ≤ 2*h+l+2) :
    Tree 0 h (fun X => Valid U ((a::b::p)::(c::q)::R).length ((a::b::p)::(c::q)::R) X ∧
      Touch [a,c] X) := by
  simp only [List.flatten_cons,List.length_append,List.length_cons] at room long short
  rw [show h=h-1+1 by omega]
  apply ask_small [a,b] (by simp)
  · have wc : Family U ((c::q)::(a::b::p)::R) := w.perm (.swap _ _ _)
    have fs := lose_two wc.tail (by omega)
    have free : c ∉ (p::R).flatten := by
      intro mem
      apply wc.fresh List.mem_cons_self
      rw [List.flatten_cons] at mem ⊢
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
    have bound : ∀ r ∈ p::R, 4 ≤ r.length := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | old
      · omega
      exact lo _ old
    have t := sharp_finish (b := 0) fs bound
    have fx := fixed w.unique free (remap List.erase_subset t)
    apply Tree.mono (Tree.lift fx (by rw [List.flatten_cons,List.length_append]; omega : _ ≤ h-1))
    rintro X ⟨⟨hx,hit⟩,miss⟩
    have ax : a ∉ X := fun m => miss ⟨_,m,List.mem_cons_self⟩
    have cx : c ∈ X := by
      obtain ⟨i,ix,iq⟩ := hit
      rcases List.mem_cons.mp iq with rfl | iq
      · exact False.elim (ax ix)
      exact (List.mem_singleton.mp iq) ▸ ix
    exact ⟨miss_two (tailValid (swap hx)) miss,cx⟩
  · have bound : ∀ r ∈ (c::q)::R, 4 ≤ r.length := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | old
      · rw [List.length_cons]
        omega
      exact lo _ old
    have t := final_pair (h := h-1) w (by simp [List.cons_subset] : [a,b] ⊆ a::b::p)
      bound (by rw [List.flatten_cons,List.length_append,List.length_cons]; omega)
    exact Tree.mono t (fun _ hx => ⟨hx.1.1,hx.2⟩)

end HHW.Budget.Extra
