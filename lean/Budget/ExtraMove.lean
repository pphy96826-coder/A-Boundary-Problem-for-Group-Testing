import Budget.Equal

/-!
# Small queries when one large test is available in reserve

An extra increasing condition is kept on the inputs. It is used
for the union of the prefixes after the final large positive answer.
The capacity at threshold a measures the number of labels in excess
of a in each group, with a separate truncation at zero per group.
-/

namespace HHW.Budget.Extra

open Equal
open Lower (Touch Valid avoid)
open Marked (effective sizes)

variable {a b c d h n : Nat} {U V X q p r : List Nat} {R S : List (List Nat)}
  {P : List Nat → Prop} {i j : Int}

def capacity (i : Int) : List (List Nat) → Int
  | [] => 0
  | p::R => max 0 ((p.length : Int)-i) + capacity i R

theorem capacity_nonneg (i : Int) (R : List (List Nat)) : 0 ≤ capacity i R := by
  induction R with
  | nil => exact Int.le_refl _
  | cons p R ih => rw [capacity]; omega

theorem capacity_anti (le : i ≤ j) (R : List (List Nat)) : capacity j R ≤ capacity i R := by
  induction R with
  | nil => exact Int.le_refl _
  | cons p R ih => rw [capacity,capacity]; omega

theorem capacity_perm (e : R.Perm S) (i : Int) : capacity i R = capacity i S := by
  induction e with
  | nil => rfl
  | cons p e ih => rw [capacity,capacity,ih]
  | swap p q R => simp only [capacity]; omega
  | trans _ _ a b => exact a.trans b

/-- In particular two sufficiently large specified groups remain
    separate, and none of their untested labels is lost. -/
structure Change (q : List Nat) (R S : List (List Nat)) : Prop where
  smaller : ∀ p ∈ S, ∃ r ∈ R, p.length ≤ r.length
  long : ∀ p ∈ R, 4 ≤ p.length → ∃ t ∈ S, avoid p q ⊆ t ∧ t ⊆ p
  price : ∀ i, capacity i S ≤ capacity i R

theorem Change.drop (hp : p ∈ R) (short : p.length < 4) : Change q R (R.erase p) := by
  have e := List.perm_cons_erase hp
  refine ⟨fun r hr => ⟨r,List.erase_subset hr,Nat.le_refl _⟩,?_,?_⟩
  · intro r hr len
    have mem : r ∈ R.erase p :=
      (List.mem_cons.mp (e.subset hr)).resolve_left (by rintro rfl; omega)
    exact ⟨r,mem,(List.filter_sublist ..).subset,List.Subset.refl _⟩
  · intro i
    rw [capacity_perm e,capacity]
    omega

theorem Change.replace (hp : p ∈ R) (short : p.length < 4) (len : r.length ≤ p.length) :
    Change q R (r::R.erase p) := by
  have old := Change.drop (q := q) hp short
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | mem
    · exact ⟨p,hp,len⟩
    · exact old.smaller _ mem
  · intro t ht big
    obtain ⟨x,hx,sub,le⟩ := old.long t ht big
    exact ⟨x,.tail _ hx,sub,le⟩
  · intro i
    rw [capacity_perm (List.perm_cons_erase hp),capacity,capacity]
    omega

theorem Change.cut (q : List Nat) (R : List (List Nat)) :
    Change q R (R.map (fun p => avoid p q)) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact ⟨p,hp,List.length_filter_le ..⟩
  · intro p hp _
    exact ⟨_,List.mem_map_of_mem hp,List.Subset.refl _,(List.filter_sublist ..).subset⟩
  · intro i
    induction R with
    | nil => exact Int.le_refl _
    | cons p R ih =>
      have le : (avoid p q).length ≤ p.length := List.length_filter_le ..
      rw [List.map_cons,capacity,capacity]
      omega

def Rising (P : List Nat → Prop) : Prop := ∀ a X, P X → P (a::X)

def Good (U : List Nat) (d : Nat) (R : List (List Nat)) (P : List Nat → Prop)
    (X : List Nat) : Prop := Valid U (d+R.length) R X ∧ P X

theorem choose_fixed (w : Family U R) (rise : Rising P) (hp : p ∈ R)
    (hit : Touch q p)
    (yes : Tree b h (fun X => Good U d R P X ∧ Touch q X)) :
    ∃ V, Family V (R.erase p) ∧ V.length+1 = U.length ∧
      Tree b h (Good V d (R.erase p) P) := by
  obtain ⟨a,ap,aq⟩ := hit
  have front := w.front hp
  have ha := w.items hp ap
  have len : (R.erase p).length+1 = R.length := (List.perm_cons_erase hp).length_eq.symm
  refine ⟨U.erase a, front.tail.erase (front.fresh ap),
    (List.perm_cons_erase ha).length_eq.symm,?_⟩
  apply Contract.simulate_a (a := a) yes
  rintro X ⟨hx,cond⟩
  have t := Lower.Pair.cons_valid hx
    (fun m => w.unique.not_mem_erase (hx.2.1 m)) List.erase_subset ha ap
  refine ⟨⟨⟨t.1,t.2.1,by have := t.2.2.1; omega,?_⟩,rise _ _ cond⟩,
    Lower.Pair.touch_cons.mpr (.inl aq)⟩
  exact fun r hr => t.2.2.2 _ ((List.perm_cons_erase hp).subset hr)

def clip (q : List Nat) (R : List (List Nat)) : List (List Nat) :=
  R.map (fun p => avoid p q)

theorem clip_flat (q : List Nat) (R : List (List Nat)) :
    (clip q R).flatten = avoid R.flatten q := List.filter_flatten.symm

theorem clip_len (q : List Nat) (R : List (List Nat)) : (clip q R).length = R.length :=
  List.length_map _

theorem choose_cut (w : Family U R) (safe : ∀ p ∈ R, 2 ≤ (avoid p q).length)
    (no : Tree b h (fun X => Good U d R P X ∧ ¬ Touch q X)) :
    Family (avoid U q) (clip q R) ∧ Tree b h (Good (avoid U q) d (clip q R) P) := by
  refine ⟨⟨w.unique.sublist (List.filter_sublist ..),?_,?_,?_⟩,?_⟩
  · rw [clip_flat]
    exact w.apart.sublist (List.filter_sublist ..)
  · rw [clip_flat]
    exact List.filter_subset _ w.sub
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact safe p hp
  · apply no.mono
    rintro X ⟨⟨nd,sub,lx,hit⟩,cond⟩
    refine ⟨⟨⟨nd,fun _ hx => (List.mem_filter.mp (sub hx)).1,
      lx.trans (congrArg (d+·) (clip_len q R)),?_⟩,cond⟩,?_⟩
    · intro p hp
      obtain ⟨i,ix,iq⟩ := hit (avoid p q) (List.mem_map_of_mem hp)
      exact ⟨i,ix,(List.mem_filter.mp iq).1⟩
    · rintro ⟨a,ax,aq⟩
      exact of_decide_eq_true (List.mem_filter.mp (sub ax)).2 aq

theorem choose_shrink (w : Family U R) (hp : p ∈ R) (lo : 2 ≤ (effective p q).length)
    (yes : Tree b h (fun X => Good U d R P X ∧ Touch q X)) :
    Family U (effective p q::R.erase p) ∧
      Tree b h (Good U d (effective p q::R.erase p) P) := by
  have front := w.front hp
  have e := List.perm_cons_erase hp
  have sub : effective p q ⊆ p := (List.filter_sublist ..).subset
  refine ⟨front.shorter (List.filter_sublist ..) lo,?_⟩
  apply yes.mono
  rintro X ⟨⟨nx,sx,lx,hit⟩,cond⟩
  obtain ⟨i,ix,iq⟩ := hit _ List.mem_cons_self
  refine ⟨⟨⟨nx,sx,lx.trans (congrArg (d+·) e.length_eq.symm),?_⟩,cond⟩,
    i,ix,effective_sub iq⟩
  intro l hl
  rcases List.mem_cons.mp (e.subset hl) with rfl | hr
  · exact ⟨i,ix,sub iq⟩
  · exact hit l (.tail _ hr)

theorem small (w : Family U R) (rise : Rising P) (size : q.length ≤ 2)
    (no : Tree b h (fun X => Good U d R P X ∧ ¬ Touch q X))
    (yes : Tree b h (fun X => Good U d R P X ∧ Touch q X)) :
    ∃ V S, Family V S ∧ S.length ≤ R.length ∧ U.length ≤ V.length+2 ∧
      U.length+R.length ≤ V.length+S.length+2 ∧ R.flatten.length ≤ S.flatten.length+2 ∧
      Change q R S ∧ Tree b h (Good V d S P) := by
  classical
  by_cases bad : ∃ p ∈ R, (avoid p q).length < 2
  · obtain ⟨p,hp,tiny⟩ := bad
    have len := w.size p hp
    have count := sizes p q
    have bound := effective_le (w.front hp).head q
    have e := List.perm_cons_erase hp
    have mark := e.length_eq
    have weight := e.flatten.length_eq
    rw [List.flatten_cons,List.length_append] at weight
    by_cases pair : p.length = 2
    · have hit : Touch q p := by
        have pos : effective p q ≠ [] := fun e => by rw [e] at count; simp at count; omega
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ pos
        exact ⟨i,(List.mem_filter.mp hi).1,effective_sub hi⟩
      obtain ⟨V,f,lv,t⟩ := choose_fixed w rise hp hit yes
      rw [List.length_cons] at mark
      exact ⟨V,_,f,by omega,by omega,by omega,by omega,Change.drop hp (by omega),t⟩
    obtain ⟨f,t⟩ := choose_shrink w hp (by omega : 2 ≤ (effective p q).length) yes
    refine ⟨U,_,f,by rw [List.length_cons] at mark ⊢; omega,by omega,
      by rw [List.length_cons] at mark ⊢; omega,?_,Change.replace hp (by omega) (by omega),t⟩
    rw [List.flatten_cons,List.length_append]
    omega
  · obtain ⟨f,t⟩ := choose_cut w (fun p hp => Nat.le_of_not_gt (fun lt => bad ⟨p,hp,lt⟩)) no
    have ua := sizes U q
    have ub := effective_le w.unique q
    have sa := sizes R.flatten q
    have sb := effective_le w.apart q
    refine ⟨_,_,f,by rw [clip_len]; omega,by omega,by rw [clip_len]; omega,?_,Change.cut q R,t⟩
    rw [clip_flat]
    omega

end HHW.Budget.Extra
