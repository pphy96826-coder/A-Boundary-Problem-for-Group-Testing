import Budget.ExtraMove

/-!
# Prefix obstruction at a final large test

The union of the tested portions of the marks is called the prefix
condition. At doubled height deficit at least four, two marks cannot
both have tested portions and short untested tails. The proof follows
a small-query branch preserving both of these properties.
-/

namespace HHW.Budget.Extra

open Equal
open Lower (Touch Valid avoid)
open Marked (effective sizes)

variable {b h : Nat} {U X q p r Q : List Nat} {R S : List (List Nat)}
  {F : List Nat → Prop}

theorem alone (w : Family U R) (hp : p ∈ R) (hr : r ∈ R) (ne : p ≠ r) :
    r ∈ R.erase p ∧ ¬Touch p r := by
  have mem := (List.mem_cons.mp ((List.perm_cons_erase hp).subset hr)).resolve_left (Ne.symm ne)
  refine ⟨mem,?_⟩
  rintro ⟨i,ir,ip⟩
  exact (w.front hp).fresh ip (List.mem_flatten.mpr ⟨r,mem,ir⟩)

theorem active (hit : Touch Q p) : 1 ≤ (effective p Q).length := by
  obtain ⟨a,ap,aq⟩ := hit
  exact List.length_pos_of_mem (a := a) (List.mem_filter.mpr ⟨ap,decide_eq_true aq⟩)

theorem inactive (empty : ¬ Touch Q p) : (effective p Q).length = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ ne
  exact empty ⟨a,(List.mem_filter.mp ha).1,effective_sub ha⟩

theorem tail_le (w : Family U R) (hp : p ∈ R) (sub : p ⊆ r) (Q : List Nat) :
    (avoid p Q).length ≤ (avoid r Q).length :=
  ((w.front hp).head.sublist (List.filter_sublist ..)).length_le_of_subset (List.filter_subset _ sub)

/-- Forcing a given group to meet the query leaves all other groups
    independent. A single tested label is already determined. -/
theorem force (w : Family U R) (hp : p ∈ R) (hit : Touch Q p)
    (cover : ∀ X, Valid U (0+R.length) R X → Touch (effective p Q) X → F X)
    (t : Tree 0 h F) :
    R.flatten.length ≤ 2*h + (avoid p Q).length +
      (if (effective p Q).length=1 then 1 else 0) := by
  have count := sizes p Q
  have len := active hit
  have e := List.perm_cons_erase hp
  have sum := e.flatten.length_eq
  rw [List.flatten_cons,List.length_append] at sum
  by_cases one : (effective p Q).length = 1
  · have yes : Tree 0 h (fun X => Good U 0 R (fun _ => True) X ∧ Touch (effective p Q) X) :=
      t.mono (fun X hx => cover X hx.1.1 hx.2)
    have touch : Touch (effective p Q) p := by
      obtain ⟨a,ap,aq⟩ := hit
      exact ⟨a,ap,List.mem_filter.mpr ⟨ap,decide_eq_true aq⟩⟩
    obtain ⟨V,f,_,u⟩ := choose_fixed w (fun _ _ _ => trivial) hp touch yes
    have pay := terminal f (u.mono (fun _ hx => ⟨hx,trivial⟩))
    rw [if_pos one]
    omega
  have sub : effective p Q ⊆ p := (List.filter_sublist ..).subset
  have f := (w.front hp).shorter (q := effective p Q) (List.filter_sublist ..) (by omega)
  have bound : Solve 0 h U (0+(effective p Q::R.erase p).length) (effective p Q::R.erase p) := by
    apply Tree.mono t
    intro X hx
    apply cover _ _ (headValid hx)
    have n : (effective p Q::R.erase p).length = R.length := e.length_eq.symm
    rw [n] at hx
    exact subValid hx (List.Subset.refl _) (by
      intro l hl
      rcases List.mem_cons.mp (e.subset hl) with rfl | old
      · exact ⟨_,List.mem_cons_self,sub⟩
      · exact ⟨_,.tail _ old,List.Subset.refl _⟩)
  have pay := terminal f bound
  rw [List.flatten_cons,List.length_append] at pay
  omega

theorem prefix_bound (w : Family U R) (hp : p ∈ R) (hit : Touch Q p)
    (t : Tree 0 h (Good U 0 R (Touch Q))) :
    R.flatten.length ≤ 2*h+(avoid p Q).length+(if (effective p Q).length=1 then 1 else 0) := by
  apply force w hp hit _ t
  rintro X hx ⟨a,ax,aq⟩
  exact ⟨hx,a,ax,effective_sub aq⟩

theorem survives (w : Family U R) (hp : p ∈ R) (hit : Touch Q p)
    (short : (avoid p Q).length+2*(h+1) ≤ R.flatten.length)
    (yes : Tree 0 h (fun X => Good U 0 R (Touch Q) X ∧ Touch q X)) :
    Touch Q (avoid p q) := by
  apply Classical.byContradiction
  intro miss
  have cover : ∀ X, Valid U (0+R.length) R X → Touch (effective p Q) X →
      Good U 0 R (Touch Q) X ∧ Touch q X := by
    rintro X hx ⟨a,ax,aq⟩
    have ap := (List.mem_filter.mp aq).1
    have ha := effective_sub aq
    have mem : a ∈ q := by
      apply Classical.byContradiction
      intro ne
      exact miss ⟨a,List.mem_filter.mpr ⟨ap,decide_eq_true ne⟩,ha⟩
    exact ⟨⟨hx,a,ax,ha⟩,a,ax,mem⟩
  have pay := force w hp hit cover yes
  split at pay <;> omega

theorem prefix_long (w : Family U R) (hp : p ∈ R) (hit : Touch Q p)
    (t : Tree 0 h (Good U 0 R (Touch Q))) (gap : 2*h+4 ≤ R.flatten.length) :
    4 ≤ p.length := by
  have bound := prefix_bound w hp hit t
  have pos := active hit
  have split := sizes p Q
  split at bound <;> omega

theorem unique_short (w : Family U R) (t : Tree 0 h (Good U 0 R (Touch Q)))
    (gap : 2*h+4 ≤ R.flatten.length)
    (hp : p ∈ R) (hr : r ∈ R) (hitp : Touch Q p) (hitr : Touch Q r)
    (shortp : (avoid p Q).length+2*h ≤ R.flatten.length)
    (shortr : (avoid r Q).length+2*h ≤ R.flatten.length) : p = r := by
  induction h generalizing U R p r with
  | zero =>
    apply Classical.byContradiction
    intro ne
    have mem := (alone w hp hr ne).1
    have len := prefix_long w hr hitr t gap
    have below : r.length ≤ (R.erase p).flatten.length :=
      (w.front hr).head.length_le_of_subset (fun _ hi => List.mem_flatten.mpr ⟨_,mem,hi⟩)
    have sum := (List.perm_cons_erase hp).flatten.length_eq
    rw [List.flatten_cons,List.length_append] at sum
    have cap := prefix_bound w hp hitp t
    have div := sizes p Q
    split at cap <;> omega
  | succ h ih =>
    obtain ⟨b,q,le,kind,no,yes⟩ := ask t
    have bz : b=0 := by omega
    subst b
    have rise : Rising (Touch Q) := fun _ _ hit => Lower.Pair.touch_cons.mpr (.inr hit)
    obtain ⟨V,S,f,_,_,_,charge,ch,u⟩ := small w rise (kind.resolve_right (by omega)) no yes
    obtain ⟨p',mp,subp,backp⟩ := ch.long p hp (prefix_long w hp hitp t gap)
    obtain ⟨r',mr,subr,backr⟩ := ch.long r hr (prefix_long w hr hitr t gap)
    obtain ⟨a,ap,aq⟩ := survives w hp hitp shortp yes
    obtain ⟨c,cr,cq⟩ := survives w hr hitr shortr yes
    have lenp := tail_le f mp backp Q
    have lenr := tail_le f mr backr Q
    have same := ih f u (by omega) mp mr ⟨a,subp ap,aq⟩ ⟨c,subr cr,cq⟩ (by omega) (by omega)
    subst r'
    apply Classical.byContradiction
    intro ne
    exact (alone w hp hr ne).2 ⟨a,backr (subp ap),backp (subp ap)⟩

end HHW.Budget.Extra
