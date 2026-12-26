import Budget.MarkedBase

/-!
# Disjoint marked sets of arbitrary sizes

Each marked set contains at least two labels and is required to contain
a defective. The sets need not have equal sizes. Compression will only
be used to bound numerical parameters, never to claim an extra saving
for a defective arbitrarily fixed inside an overlapping pool.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid avoid)

variable {a b c d h i n : Nat} {U V X q p : List Nat} {R S : List (List Nat)}
  {P Q : List Nat → Prop}

/-- An embedding with a left inverse on V. Queries are pulled back by
    deleting labels outside the image and mapping the others. -/
theorem relabel (f g : Nat → Nat) (fg : ∀ i ∈ V, g (f i) = i)
    (t : Tree b h P) (sub : ∀ X, Q X → X ⊆ V ∧ P (X.map f)) : Tree b h Q := by
  have back {X : List Nat} (sx : X ⊆ V) : (X.map f).map g = X := by
    rw [List.map_map]
    exact (List.map_congr_left (g := id) (fun i hi => fg i (sx hi))).trans (List.map_id X)
  induction t generalizing Q with
  | leaf one =>
    apply Tree.leaf
    intro X Y hx hy
    obtain ⟨sx,px⟩ := sub X hx
    obtain ⟨sy,py⟩ := sub Y hy
    have eq := (one _ _ px py).map g
    rwa [back sx, back sy] at eq
  | ask r cost small _ _ no yes =>
    let q := (r.filter fun i => f (g i) == i).map g
    have le : q.length ≤ r.length := by
      unfold q
      rw [List.length_map]
      exact List.length_filter_le ..
    have pull {X : List Nat} (sx : X ⊆ V) : Touch q X ↔ Touch r (X.map f) := by
      constructor
      · rintro ⟨i,ix,iq⟩
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp iq
        obtain ⟨jr,eq⟩ := List.mem_filter.mp hj
        exact ⟨j, List.mem_map.mpr ⟨_,ix,beq_iff_eq.mp eq⟩, jr⟩
      · rintro ⟨j,jx,jr⟩
        obtain ⟨i,ix,rfl⟩ := List.mem_map.mp jx
        have inv := fg i (sx ix)
        exact ⟨i,ix,List.mem_map.mpr ⟨_,List.mem_filter.mpr
          ⟨jr,beq_iff_eq.mpr (congrArg f inv)⟩, inv⟩⟩
    refine .ask q cost (small.imp_left (Nat.le_trans le ·)) (no ?_) (yes ?_)
    · rintro X ⟨hx,miss⟩
      have a := sub X hx
      exact ⟨a.1,a.2,mt (pull a.1).mpr miss⟩
    · rintro X ⟨hx,hit⟩
      have a := sub X hx
      exact ⟨a.1,a.2,(pull a.1).mp hit⟩

private theorem injective_map (f g : Nat → Nat) (fg : ∀ i ∈ V, g (f i) = i)
    (nd : X.Nodup) (sub : X ⊆ V) : (X.map f).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ nd
  intro i j hi hj ne eq
  have h := congrArg g eq
  rw [fg _ (sub hi), fg _ (sub hj)] at h
  exact ne h

theorem full_iff (nd : U.Nodup) :
    Solve b h U d [] ↔ Solvable b U.length d h := by
  let f (i : Nat) := U[i]?.getD 0
  let g (a : Nat) := U.idxOf a
  have fg : ∀ i ∈ List.range U.length, g (f i) = i := by
    intro i hi
    have lt := List.mem_range.mp hi
    unfold f g
    rw [List.getElem?_eq_getElem lt]
    exact nd.idxOf_getElem i lt
  have gf : ∀ a ∈ U, f (g a) = a := by
    intro a ha
    have lt := List.idxOf_lt_length_iff.mpr ha
    unfold f g
    rw [List.getElem?_eq_getElem lt]
    exact List.getElem_idxOf lt
  constructor
  · intro t
    apply relabel f g fg t
    rintro X ⟨nx,sx,lx,_⟩
    refine ⟨sx,injective_map f g fg nx sx,?_, by simp [lx],by simp⟩
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have lt := List.mem_range.mp (sx hi)
    unfold f
    rw [List.getElem?_eq_getElem lt]
    exact List.getElem_mem lt
  · intro t
    apply relabel g f gf t
    rintro X ⟨nx,sx,lx,_⟩
    refine ⟨sx,injective_map g f gf nx sx,?_,by simp [lx],by simp⟩
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (List.idxOf_lt_length_iff.mpr (sx ha))

structure Family (U : List Nat) (R : List (List Nat)) : Prop where
  unique : U.Nodup
  apart : R.flatten.Nodup
  sub : R.flatten ⊆ U
  size : ∀ p ∈ R, 2 ≤ p.length

theorem Family.items (w : Family U R) (hp : p ∈ R) : p ⊆ U :=
  fun _ hi => w.sub (List.mem_flatten.mpr ⟨_,hp,hi⟩)

theorem Family.front (w : Family U R) (hp : p ∈ R) : Family U (p :: R.erase p) := by
  have perm := List.perm_cons_erase hp
  exact ⟨w.unique, perm.flatten.nodup w.apart, perm.flatten.symm.subset.trans w.sub,
    fun l hl => w.size l (perm.symm.subset hl)⟩

theorem Family.head (w : Family U (p :: R)) : p.Nodup := by
  have nd := w.apart
  rw [List.flatten_cons, List.nodup_append] at nd
  exact nd.1

theorem Family.fresh (w : Family U (p :: R)) (mem : a ∈ p) : a ∉ R.flatten := by
  have nd := w.apart
  rw [List.flatten_cons, List.nodup_append] at nd
  exact fun m => nd.2.2 a mem a m rfl

theorem Family.tail (w : Family U (p :: R)) : Family U R := by
  have nd := w.apart
  rw [List.flatten_cons, List.nodup_append] at nd
  refine ⟨w.unique, nd.2.1, ?_, fun l hl => w.size l (.tail _ hl)⟩
  intro i hi
  apply w.sub
  rw [List.flatten_cons]
  exact List.mem_append_right _ hi

theorem Family.erase (w : Family U R) (free : a ∉ R.flatten) : Family (U.erase a) R := by
  refine ⟨w.unique.erase _, w.apart, ?_, w.size⟩
  intro i hi
  exact w.unique.mem_erase_iff.mpr ⟨by rintro rfl; exact free hi, w.sub hi⟩

theorem Family.insert (w : Family U R) (nd : p.Nodup) (len : 2 ≤ p.length)
    (sub : p ⊆ U) (free : ¬ Touch p R.flatten) : Family U (p :: R) := by
  refine ⟨w.unique, ?_, ?_, ?_⟩
  · rw [List.flatten_cons, List.nodup_append]
    refine ⟨nd, w.apart, ?_⟩
    rintro i ip j jr rfl
    exact free ⟨_,jr,ip⟩
  · rw [List.flatten_cons]
    intro i hi
    exact (List.mem_append.mp hi).elim (fun h => sub h) (fun h => w.sub h)
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | prev
    · exact len
    · exact w.size l prev

theorem Family.realize (w : Family U R) (le : d+R.length ≤ U.length) :
    ∃ X, Valid U (d+R.length) R X := by
  induction R generalizing U with
  | nil =>
    exact ⟨U.take d, w.unique.sublist (List.take_sublist ..), List.take_subset _ _,
      by simp [Nat.min_eq_left (show d ≤ U.length from le)], by simp⟩
  | cons p R ih =>
    have len := w.size p List.mem_cons_self
    obtain ⟨a,ap⟩ := List.exists_mem_of_ne_nil p (by rintro rfl; simp at len)
    have ha := w.items List.mem_cons_self ap
    have wa := w.tail.erase (w.fresh ap)
    rw [List.length_cons] at le
    obtain ⟨X, hx⟩ := ih wa (by rw [List.length_erase_of_mem ha]; omega)
    exact ⟨a :: X, Lower.Pair.cons_valid hx
      (fun m => w.unique.not_mem_erase (hx.2.1 m)) List.erase_subset ha ap⟩

theorem Family.card (w : Family U R) : 2*R.length ≤ U.length := by
  have bound : 2*R.length ≤ R.flatten.length := by
    induction R with
    | nil => exact Nat.le_refl _
    | cons p R ih =>
      have l := w.size p List.mem_cons_self
      have prev := ih w.tail
      rw [List.flatten_cons, List.length_append, List.length_cons]
      omega
  exact Nat.le_trans bound (w.apart.length_le_of_subset w.sub)

/-- Contract an arbitrary mark by restricting it to two of its labels.
    Other marks may have any sizes and are left intact. -/
theorem Family.compress (w : Family U R) (lt : d+R.length < U.length)
    (t : Solve b h U (d+R.length) R) :
    R.length ≤ h ∧ Solvable b (U.length-R.length) d (h-R.length) := by
  induction R generalizing U h with
  | nil => exact ⟨Nat.zero_le _, (full_iff w.unique).mp t⟩
  | cons p R ih =>
    have len := w.size p List.mem_cons_self
    obtain ⟨a,c,p',rfl⟩ : ∃ a c p', p = a :: c :: p' := by
      match p with
      | [] => simp at len
      | [_] => simp at len
      | a :: c :: p' => exact ⟨a,c,p',rfl⟩
    have ha : a ∈ U := w.items List.mem_cons_self List.mem_cons_self
    have hc : c ∈ U := w.items List.mem_cons_self (.tail _ List.mem_cons_self)
    have ne : a ≠ c := by
      rintro rfl
      exact (List.nodup_cons.mp w.head).1 List.mem_cons_self
    have wa := w.tail.erase (w.fresh (a := a) List.mem_cons_self)
    have fc := w.fresh (a := c) (.tail _ List.mem_cons_self)
    have hc' : c ∈ U.erase a := w.unique.mem_erase_iff.mpr ⟨Ne.symm ne, hc⟩
    have fresh : ∀ X, Valid (U.erase a) (d+R.length) R X → a ∉ X :=
      fun _ hx m => w.unique.not_mem_erase (hx.2.1 m)
    have left : ∀ X, Valid (U.erase a) (d+R.length) R X →
        Valid U (d+R.length+1) ((a::c::p') :: R) (a :: X) :=
      fun X hx => Lower.Pair.cons_valid hx (fresh X hx) List.erase_subset ha List.mem_cons_self
    rw [List.length_cons] at lt ⊢
    cases h with
    | zero =>
      have wc := wa.erase fc
      obtain ⟨X,hx⟩ := wc.realize (d := d) (by
        rw [List.length_erase_of_mem hc', List.length_erase_of_mem ha]
        omega)
      have sub : (U.erase a).erase c ⊆ U := List.erase_subset.trans List.erase_subset
      have ax : a ∉ X := fun m => w.unique.not_mem_erase (List.erase_subset (hx.2.1 m))
      have cx : c ∉ X := fun m => wa.unique.not_mem_erase (hx.2.1 m)
      have same := Lower.Pair.zero_unique (Tree.forget t)
        (Lower.Pair.cons_valid hx ax sub ha List.mem_cons_self)
        (Lower.Pair.cons_valid hx cx sub hc (.tail _ List.mem_cons_self))
      exact False.elim (ax ((List.mem_cons.mp (same.subset List.mem_cons_self)).resolve_left ne))
    | succ h =>
      have u : Solve b h (U.erase a) (d+R.length) R := by
        apply Contract.compress ne t (fun X hx => hx.1) fresh
          (Lower.Pair.valid_closed (fun q hq m => fc (List.mem_flatten.mpr ⟨q,hq,m⟩))) left
        intro X hx
        by_cases cx : c ∈ X
        · simp only [Lower.Pair.turn,if_pos cx]
          exact left X hx
        · simp only [Lower.Pair.turn,if_neg cx]
          exact Lower.Pair.cons_valid hx cx List.erase_subset hc (.tail _ List.mem_cons_self)
      obtain ⟨cost,result⟩ := ih wa (by rw [List.length_erase_of_mem ha]; omega) u
      rw [List.length_erase_of_mem ha, Nat.sub_sub, Nat.add_comm 1] at result
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨by omega,result⟩

end HHW.Budget.Equal
