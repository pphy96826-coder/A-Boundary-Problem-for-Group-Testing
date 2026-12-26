import Budget.EqualTools

/-!
# Resolving marked sets with small tests

An isolated positive set can be resolved for the cost of half its size
rounded up, leaving one fewer defective in the remaining problem.
Two odd sets of sizes at least five can share the rounding cost through
a final three-by-five cross test.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid)

variable {a b c d h k : Nat} {U X p q : List Nat} {R S : List (List Nat)}

theorem Family.perm (w : Family U R) (e : R.Perm S) : Family U S :=
  ⟨w.unique,e.flatten.nodup w.apart,e.flatten.symm.subset.trans w.sub,
    fun p hp => w.size p (e.symm.subset hp)⟩

theorem permute (e : S.Perm R) (s : Solve b h U d R) : Solve b h U d S :=
  subSolve (List.Subset.refl _) (fun p hp => ⟨p,e.symm.subset hp,List.Subset.refl _⟩) s

private theorem unpair (nd : U.Nodup) (free : ¬ Touch [a,c] R.flatten)
    (t : Solve b h U d R) : Solve b (h+1) U (d+1) ([a,c]::R) :=
  pair nd (fun m => free ⟨_,m,List.mem_cons_self⟩)
    (fun m => free ⟨_,m,.tail _ List.mem_cons_self⟩) (remap List.erase_subset t)

theorem one_mark (nd : U.Nodup) (free : ¬ Touch p R.flatten) (lo : 1 ≤ p.length)
    (t : Solve b h U d R) : Solve b (h+(p.length+1)/2) U (d+1) (p::R) := by
  induction len : p.length using Nat.strongRecOn generalizing p with
  | ind m ih =>
    match p with
    | [] => simp at lo
    | [a] =>
      have fa : a ∉ R.flatten := fun mem => free ⟨_,mem,List.mem_cons_self⟩
      apply Tree.lift _ (by omega : h ≤ h+(m+1)/2)
      apply Tree.mono (fixed nd fa (remap List.erase_subset t))
      intro X hx
      obtain ⟨i,ix,iq⟩ := headValid hx
      exact ⟨tailValid hx,(List.mem_singleton.mp iq) ▸ ix⟩
    | [a,c] =>
      simp at len
      subst m
      exact unpair nd free t
    | a :: c :: z :: rest =>
      let s := z::rest
      change (a::c::s).length = m at len
      rw [List.length_cons,List.length_cons] at len
      have tail : ¬ Touch s R.flatten := by
        rintro ⟨i,ir,ip⟩
        exact free ⟨i,ir,.tail _ (.tail _ ip)⟩
      have front : ¬ Touch [a,c] R.flatten := by
        rintro ⟨i,ir,ip⟩
        have sub : [a,c] ⊆ a::c::s := by simp [List.cons_subset]
        exact free ⟨i,ir,sub ip⟩
      have next := ih s.length (by omega) tail (by simp [s]) rfl
      rw [show h+(m+1)/2 = h+(s.length+1)/2+1 by omega]
      apply ask_small [a,c] (by simp)
      · apply Tree.mono next
        rintro X ⟨hx,miss⟩
        exact subValid (miss_head hx miss) (List.filter_sublist ..).subset
          (fun p hp => ⟨p,hp,List.Subset.refl _⟩)
      · have len1 : 1 ≤ s.length := by simp [s]
        apply Tree.lift _ (by omega : h+1 ≤ h+(s.length+1)/2)
        apply Tree.mono (unpair nd front t)
        exact fun X hx => addValid (tailValid hx.1) hx.2

private theorem tail_one (w : Family U (p::R)) (t : Solve b h U d R) :
    Solve b (h+(p.length+1)/2) U (d+1) (p::R) :=
  one_mark w.unique (w.clear (List.Subset.refl _))
    (Nat.le_trans (by decide : 1 ≤ 2) (w.size _ List.mem_cons_self)) t

private theorem miss_one (hx : Valid U d ((a::p)::R) X) (ax : a ∉ X) :
    Valid U d (p::R) X := by
  apply addValid (tailValid hx)
  exact (Lower.Pair.cons_touch.mp (headValid hx)).resolve_left ax

private theorem solve_fixed (w : Family U (p::R)) (mem : a ∈ p)
    (t : Solve b h U d R) : Tree b h (fun X => Valid U (d+1) R X ∧ a ∈ X) :=
  fixed w.unique (w.fresh mem) (remap List.erase_subset t)

private theorem swapValid (hx : Valid U d (p::q::R) X) : Valid U d (q::p::R) X :=
  addValid (addValid (tailValid (tailValid hx)) (headValid hx)) (headValid (tailValid hx))

/-- The pair of sizes three and five costs four. After a positive cross
    test, inspect its endpoint in the five-item set. -/
private theorem final_cross {i j k l m n : Nat}
    (w : Family U ([a,i,j] :: [c,k,l,m,n] :: R)) (t : Solve b h U d R) :
    Solve b (h+4) U (d+2) ([a,i,j] :: [c,k,l,m,n] :: R) := by
  have ws : Family U ([c,k,l,m,n] :: [a,i,j] :: R) := w.perm (.swap _ _ _)
  have small := w.tail.shorter (q := [k,l,m,n]) (.cons c (.refl _)) (by simp)
  have t4 : Solve b (h+2) U (d+1) ([k,l,m,n]::R) := by simpa [Nat.add_assoc] using tail_one small t
  have t3 : Solve b (h+2) U (d+1) ([a,i,j]::R) := by simpa [Nat.add_assoc] using tail_one ws.tail t
  have reduced : Family U ([a,i,j] :: [k,l,m,n] :: R) :=
    (ws.shorter (q := [k,l,m,n]) (.cons c (.refl _)) (by simp)).perm (.swap _ _ _)
  apply ask_small [a,c] (by simp)
  · have tw := reduced.shorter (q := [i,j]) (.cons a (.refl _)) (by simp)
    have child : Solve b (h+3) U (d+2) ([i,j]::[k,l,m,n]::R) := by simpa [Nat.add_assoc] using tail_one tw t4
    apply Tree.mono child
    rintro X ⟨hx,miss⟩
    have ax : a ∉ X := fun m => miss ⟨_,m,List.mem_cons_self⟩
    have cx : c ∉ X := fun m => miss ⟨_,m,.tail _ List.mem_cons_self⟩
    exact swapValid (miss_one (swapValid (miss_one hx ax)) cx)
  · apply ask_small [c] (by simp)
    · apply Tree.mono (solve_fixed reduced (a := a) List.mem_cons_self t4)
      rintro X ⟨⟨hx,hit⟩,miss⟩
      have cx : c ∉ X := fun m => miss ⟨_,m,List.mem_cons_self⟩
      have ax : a ∈ X := by
        obtain ⟨i,ix,iq⟩ := hit
        simp only [List.mem_cons,List.not_mem_nil,or_false] at iq
        rcases iq with rfl | rfl
        · exact ix
        · exact False.elim (cx ix)
      exact ⟨miss_one (tailValid hx) cx,ax⟩
    · apply Tree.mono (solve_fixed ws (a := c) List.mem_cons_self t3)
      rintro X ⟨⟨hx,_⟩,i,ix,iq⟩
      exact ⟨tailValid (swapValid hx),(List.mem_singleton.mp iq) ▸ ix⟩

private theorem reduce_two (w : Family U ((a::c::p) :: q :: R))
    (lo : 3 ≤ p.length) (t : Solve b h U d R)
    (next : Solve b (h+(p.length+q.length)/2) U (d+2) (p::q::R)) :
    Solve b (h+((a::c::p).length+q.length)/2) U (d+2) ((a::c::p)::q::R) := by
  rw [List.length_cons,List.length_cons,
    show h+(p.length+1+1+q.length)/2 = h+(p.length+q.length)/2+1 by omega]
  apply ask_small [a,c] (by simp)
  · apply Tree.mono next
    rintro X ⟨hx,miss⟩
    exact subValid (miss_head hx miss) (List.filter_sublist ..).subset
      (fun r hr => ⟨r,hr,List.Subset.refl _⟩)
  · have tq := tail_one w.tail t
    have sub : [a,c] ⊆ a::c::p := by simp [List.cons_subset]
    have free := w.clear sub
    apply Tree.lift _ (by omega : h+(q.length+1)/2+1 ≤ h+(p.length+q.length)/2)
    apply Tree.mono (unpair w.unique free tq)
    exact fun _ hx => addValid (tailValid hx.1) hx.2

private theorem two_marks (w : Family U (p::q::R)) (lo : 3 ≤ p.length)
    (hi : 5 ≤ q.length) (op : p.length%2 = 1) (oq : q.length%2 = 1)
    (t : Solve b h U d R) : Solve b (h+(p.length+q.length)/2) U (d+2) (p::q::R) := by
  induction len : p.length+q.length using Nat.strongRecOn generalizing p q with
  | ind m ih =>
    subst m
    by_cases big : 5 ≤ p.length
    · obtain ⟨a,c,r,rfl⟩ : ∃ a c r, p = a::c::r := by
        match p with
        | [] => simp at big
        | [_] => simp at big
        | a::c::r => exact ⟨a,c,r,rfl⟩
      simp only [List.length_cons] at op big
      have wp := w.shorter (q := r) (.cons a (.cons c (.refl _))) (by omega)
      apply reduce_two w (by omega) t
      exact ih _ (by simp; omega) wp (by omega) hi (by omega) oq rfl
    by_cases big' : 7 ≤ q.length
    · obtain ⟨a,c,r,rfl⟩ : ∃ a c r, q = a::c::r := by
        match q with
        | [] => simp at big'
        | [_] => simp at big'
        | a::c::r => exact ⟨a,c,r,rfl⟩
      simp only [List.length_cons] at oq big'
      have ws : Family U ((a::c::r) :: p :: R) := w.perm (.swap _ _ _)
      have short := ws.shorter (q := r) (.cons a (.cons c (.refl _))) (by omega)
      have wp : Family U (p::r::R) := short.perm (.swap _ _ _)
      rw [Nat.add_comm p.length]
      apply permute (.swap _ _ _)
      apply reduce_two ws (by omega) t
      rw [Nat.add_comm r.length]
      apply permute (.swap _ _ _)
      exact ih _ (by simp; omega) wp lo (by omega) op (by omega) rfl
    have hp : p.length = 3 := by omega
    have hq : q.length = 5 := by omega
    obtain ⟨a,i,j,rfl⟩ : ∃ a i j, p = [a,i,j] := by
      match p with
      | [a,i,j] => exact ⟨a,i,j,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at hp
    obtain ⟨c,k,l,m,n,rfl⟩ : ∃ c k l m n, q = [c,k,l,m,n] := by
      match q with
      | [c,k,l,m,n] => exact ⟨c,k,l,m,n,rfl⟩
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at hq
    simpa using final_cross w t

/-- Paying for each odd set separately always suffices, including for
    marks of size two or three. -/
theorem rough_finish (w : Family U R) : ∃ t, Solve b t U R.length R ∧
    2*t ≤ R.flatten.length+R.length := by
  induction R with
  | nil => exact ⟨0,(full_iff w.unique).mpr (emptyBad _ _ _),by simp⟩
  | cons p R ih =>
    obtain ⟨t,s,le⟩ := ih w.tail
    refine ⟨_,tail_one w s,?_⟩
    rw [List.flatten_cons,List.length_append,List.length_cons]
    omega

/-- If all sets have size at least four, pair up the odd ones. The
    indicated overhead permits an arbitrary continuation with d further
    defectives after one is withdrawn from each mark. -/
theorem resolve_all (w : Family U R) (lo : ∀ p ∈ R, 4 ≤ p.length)
    (t : Solve b h U d []) :
    Solve b (h+(R.flatten.length+1)/2) U (d+R.length) R := by
  induction size : R.length using Nat.strongRecOn generalizing R with
  | ind m ih =>
    subst m
    by_cases even : ∃ p ∈ R, p.length%2 = 0
    · obtain ⟨p,hp,ev⟩ := even
      have perm := List.perm_cons_erase hp
      have next := ih (R.erase p).length (by have := perm.length_eq; simp at this; omega)
        (w.front hp).tail (fun l hl => lo l (List.erase_subset hl)) rfl
      have len := perm.flatten.length_eq
      rw [List.flatten_cons,List.length_append] at len
      rw [perm.length_eq,List.length_cons,← Nat.add_assoc,
        show h+(R.flatten.length+1)/2 = h+((R.erase p).flatten.length+1)/2+(p.length+1)/2
          by omega]
      exact permute perm (tail_one (w.front hp) next)
    have odd (p) (hp : p ∈ R) : p.length%2 = 1 ∧ 5 ≤ p.length := by
      have ne : p.length%2 ≠ 0 := fun eq => even ⟨p,hp,eq⟩
      have := lo p hp
      omega
    match R with
    | [] => simpa using t
    | [p] => simpa using tail_one w t
    | p::q::R =>
      obtain ⟨op,lp⟩ := odd p List.mem_cons_self
      obtain ⟨oq,lq⟩ := odd q (.tail _ List.mem_cons_self)
      have next := ih R.length (by simp; omega) w.tail.tail
        (fun l hl => lo l (.tail _ (.tail _ hl))) rfl
      have branch := two_marks w (by omega) lq op oq next
      rw [List.flatten_cons,List.flatten_cons,List.length_append,List.length_append]
      rw [show h+(p.length+(q.length+R.flatten.length)+1)/2 =
        h+(R.flatten.length+1)/2+(p.length+q.length)/2 by omega]
      exact branch

theorem sharp_finish (w : Family U R) (lo : ∀ p ∈ R, 4 ≤ p.length) :
    Solve b ((R.flatten.length+1)/2) U R.length R := by
  have t : Solve b 0 U 0 [] := (full_iff w.unique).mpr (emptyBad _ _ _)
  simpa using resolve_all w lo t

end HHW.Budget.Equal
