import Budget.ExtraLast
import Budget.ExtraTrial

/-!
# Lower bound with one large test in reserve

The capacity inequality replaces the need to label marks by their
time of creation. An oversized positive pool raises the threshold
for every mark by its excess size. Its own contribution is therefore
no greater than that of a pool of exactly the prescribed size.
-/

namespace HHW.Budget.Extra

open Equal
open Lower (Touch Valid avoid)
open Marked (effective sizes)

variable {i h n b : Nat} {U V q p : List Nat} {R S : List (List Nat)}
  {t : Trial} {j : Int}

def index (h i : Nat) (U : List Nat) (R : List (List Nat)) : Int :=
  (U.length : Int)+R.length+3*(i : Int)-2*(h : Int)

def surplus (h : Nat) (R : List (List Nat)) : Int := 2*(h : Int)-R.flatten.length

theorem critical_charge (w : Family U R) (hi : 1 ≤ i) (top : i+R.length ≤ n)
    (high : 5*(n : Int)+6 ≤ j) (score : j ≤ index h i U R)
    (s : Solve i h U (i+R.length) R) :
    (i : Int)*(j+1) ≤ surplus h R+Trial.G i := by
  unfold index at score
  have crit : Criterion gamma j.toNat i := sharper (r := i) (j := j.toNat) (by omega) (by omega)
  have bound := account crit w (Nat.le_refl _) (.inr (by omega)) s
  have y := Int.ofNat_le.mpr bound
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,
    Int.toNat_of_nonneg (by omega : 0 ≤ j)] at y
  unfold surplus Trial.G
  omega

structure Limit (t : Trial) (i h : Nat) (U : List Nat) (R : List (List Nat)) : Prop where
  peak : i+R.length ≤ t.d
  score : t.J ≤ index h i U R
  under : surplus h R ≤ t.Y i
  bound : 1 ≤ i → ∀ p ∈ R, (p.length : Int) ≤ t.B+(t.Y i-surplus h R)
  value : capacity (t.clipL+1+(t.Y i-surplus h R)) R ≤ t.credit i

theorem Limit.initial (t : Trial) : Limit t t.d t.h (List.range t.n) [] := by
  refine ⟨by simp,?_,?_,by simp,?_⟩
  · simp [index,Trial.J]
  · simp [surplus,t.top]
  · simp [capacity,t.top_credit]

theorem Limit.small (a : Limit t i (h+1) U R)
    (count : S.length ≤ R.length) (items : U.length+R.length ≤ V.length+S.length+2)
    (weight : R.flatten.length ≤ S.flatten.length+2) (e : Change q R S) :
    Limit t i h V S := by
  have reduce : surplus h S ≤ surplus (h+1) R := by unfold surplus; omega
  obtain ⟨peak,score,under,bound,value⟩ := a
  refine ⟨by omega,by unfold index at *; omega,by omega,?_,?_⟩
  · intro hi p hp
    obtain ⟨r,hr,le⟩ := e.smaller p hp
    have := bound hi r hr
    omega
  · exact Int.le_trans (capacity_anti (by omega) _) (Int.le_trans (e.price _) value)

theorem Limit.large (a : Limit t i (h+1) U R) (wide : t.Wide) (hi : 1 ≤ i)
    (len : t.K i ≤ (p.length : Int)) : Limit t (i-1) h U (p::R) := by
  obtain ⟨peak,score,under,bound,value⟩ := a
  have id : i ≤ t.d := by omega
  have step := Trial.step hi id
  have pay := Trial.pay hi id
  have diff : t.Y (i-1)-surplus h (p::R) =
      t.Y i-surplus (h+1) R+((p.length : Int)-t.K i) := by
    unfold surplus
    rw [List.flatten_cons,List.length_append]
    omega
  refine ⟨by rw [List.length_cons]; omega,?_,by omega,?_,?_⟩
  · unfold index at score ⊢
    rw [List.length_cons]
    omega
  · intro active q hq
    rcases List.mem_cons.mp hq with rfl | old
    · have := wide.previous i (by omega) id
      omega
    have := bound hi q old
    omega
  · rw [capacity]
    have lg := wide.long i hi id
    have tail := Int.le_trans (capacity_anti
      (by omega : t.clipL+1+(t.Y i-surplus (h+1) R) ≤ t.clipL+1+(t.Y (i-1)-surplus h (p::R))) R) value
    omega

theorem Limit.stop (a : Limit t 0 h U R) (wide : t.Wide) (w : Family U R)
    (s : Solve 1 h U (0+R.length) R) : t.Pass := by
  have lo := wide.last
  have under := a.under
  have mass := a.value
  apply wide.accept
  have eq : t.clipL+1+(t.Y 0-surplus h R) ≤
      (R.flatten.length : Int)-2*(h : Int)+3 := by unfold Trial.clipL Trial.L surplus; omega
  have bound := Int.le_trans (capacity_anti eq R) mass
  have cap := final_lower w (by unfold Trial.L at lo; unfold surplus at under; omega) s
  unfold surplus at under
  unfold Trial.L
  omega

private theorem free (a : Limit t i (h+1) U R) (wide : t.Wide) (hi : 1 ≤ i)
    (w : Family U R) (cost : b ≤ i)
    (yes : Tree b h (fun X => Valid U (i+R.length) R X ∧ Touch q X)) :
    ¬Touch q R.flatten := by
  rintro ⟨x,xr,xq⟩
  obtain ⟨p,hp,xp⟩ := List.mem_flatten.mp xr
  obtain ⟨V,S,w',lv,ls,wt,u⟩ := resolve w hp ⟨x,xp,xq⟩ yes
  have peak := a.peak
  have score := a.score
  have bound := a.bound hi p hp
  have cap := critical_charge w' hi (by omega) wide.score
    (by unfold index at score ⊢; omega) (Tree.weaken u cost)
  have ex := wide.exclude i hi (by omega)
  unfold surplus at cap bound
  omega

private theorem minimum (a : Limit t i (h+1) U R) (wide : t.Wide) (hi : 1 ≤ i)
    (w : Family U R) (cost : b ≤ i) (disjoint : ¬Touch q R.flatten)
    (no : Tree b h (fun X => Valid U (i+R.length) R X ∧ ¬Touch q X)) :
    t.K i ≤ ((effective U q).length : Int) := by
  apply Int.le_of_not_gt
  intro bad
  have peak := a.peak
  have id : i ≤ t.d := by omega
  have score := a.score
  have under := a.under
  have divide := sizes U q
  have gap := wide.gap i hi id
  have cap := critical_charge (w.negative disjoint) hi peak
    (by omega : 5*(t.d : Int)+6 ≤ t.J-t.K i+3)
    (by unfold index at score ⊢; omega) (Tree.weaken (miss no) cost)
  have high := (t.floor hi).2
  rw [show t.J-t.K i+3+1=t.J-t.K i+4 by omega] at cap
  unfold surplus at cap under
  omega

private theorem follow (a : Limit t i h U R) (wide : t.Wide) (w : Family U R)
    (s : Solve (i+1) h U (i+R.length) R) : t.Pass := by
  induction h generalizing U R i with
  | zero =>
    by_cases empty : i=0
    · subst i
      exact a.stop wide w s
    have eq := a.score
    have hi := wide.score
    have top := a.peak
    unfold index at eq
    obtain ⟨_,t'⟩ := w.compress (by omega) s
    have := twice_bad (by omega) (by omega) t'
    omega
  | succ h ih =>
    by_cases empty : i=0
    · subst i
      exact a.stop wide w s
    have hi : 1 ≤ i := by omega
    obtain ⟨b,q,le,kind,no,yes⟩ := ask s
    rcases kind with size | cost
    · obtain ⟨V,S,f,c,_,items,weight,e,u⟩ := small (d := i) (P := fun _ => True) w
        (fun _ _ _ => trivial) size
        (Tree.mono no (fun _ hx => ⟨hx.1.1,hx.2⟩))
        (Tree.mono yes (fun _ hx => ⟨hx.1.1,hx.2⟩))
      exact ih (a.small c items weight e) f
        (Tree.weaken (u.mono (fun _ hx => ⟨hx,trivial⟩)) le)
    have bd : b ≤ i := by omega
    have disjoint := free a wide hi w bd yes
    have len := minimum a wide hi w bd disjoint no
    have lg := wide.long i hi (Nat.le_trans (Nat.le_add_right ..) a.peak)
    have last := wide.valid
    have f := w.insert (p := effective U q) (w.unique.sublist (List.filter_sublist ..))
      (by omega) (List.filter_sublist ..).subset
      (fun ⟨x,xr,xq⟩ => disjoint ⟨x,xr,effective_sub xq⟩)
    apply ih (a.large wide hi len) f
    apply Tree.weaken _ (by omega : b ≤ i-1+1)
    apply yes.mono
    intro X hx
    obtain ⟨x,xx,xq⟩ := headValid hx
    rw [show i-1+(effective U q::R).length=i+R.length by rw [List.length_cons]; omega] at hx
    exact ⟨tailValid hx,x,xx,effective_sub xq⟩

theorem trial_lower (wide : t.Wide) (s : Solvable (t.d+1) t.n t.d t.h) : t.Pass := by
  have w : Family (List.range t.n) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  exact follow (Limit.initial t) wide w s

#print axioms trial_lower

end HHW.Budget.Extra
