import Budget.EqualBounds
import Budget.EqualFinish

/-!
# Fourteen items and two defectives

A cap of two large tests cannot attain height seven. This is the
instance immediately below the uniform critical-budget threshold.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid avoid count binom)
open Marked (effective sizes)

variable {b h : Nat} {U p q : List Nat} {R : List (List Nat)}

private theorem positive_submark (sub : p ⊆ q)
    (yes : Tree b h (fun X => Valid U 2 [] X ∧ Touch q X)) :
    Solve b h U 2 [p] := by
  apply yes.mono
  intro X hx
  obtain ⟨i,ix,ip⟩ := headValid hx
  exact ⟨tailValid hx,i,ix,sub ip⟩

/-- Four marked among seven labels already give eighteen possibilities. -/
private theorem too_many (w : Family U [p]) (wide : 7 ≤ U.length) (big : 4 ≤ p.length)
    (t : Solve b 4 U 2 [p]) : False := by
  have four : (p.take 4).length = 4 := by rw [List.length_take, Nat.min_eq_left big]
  have fam := w.shorter (List.take_sublist 4 p) (by omega)
  obtain ⟨r,nd,sub,len,free⟩ := fam.free_set (k := 3) (by simp [four]; omega)
  let V := p.take 4 ++ r
  have nv : V.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨fam.head,nd,?_⟩
    rintro i ip j jr rfl
    exact free ⟨i,List.mem_flatten.mpr ⟨_,List.mem_cons_self,ip⟩,jr⟩
  have sv : V ⊆ U := by
    intro i hi
    exact (List.mem_append.mp hi).elim (fun z => fam.items List.mem_cons_self z) (fun z => sub z)
  have nv7 : V.length = 7 := by simp [V,four,len]
  have av := avoid_len nv fam.head (show p.take 4 ⊆ V from List.subset_append_left _ _)
  have nv3 : (avoid V (p.take 4)).length = 3 := by omega
  have step : Solve b 4 V 2 [p.take 4] := by
    apply subSolve sv _ t
    rintro s hs
    rw [List.mem_singleton] at hs
    subst s
    exact ⟨_,List.mem_cons_self,List.take_subset ..⟩
  have cap := Lower.count_le nv (Tree.forget step)
  have eq := Lower.count_split V 2 [] (p.take 4)
  change binom V.length 2 = binom (avoid V (p.take 4)).length 2 + count V 2 [p.take 4] at eq
  rw [nv7,nv3,show binom 7 2 = 21 by decide +kernel,show binom 3 2 = 3 by decide +kernel] at eq
  omega

/-- If a query includes at least two members of the mark, its positive
    answer already allows us to compress a specified positive pair. -/
private theorem pair_compress (w : Family U [p]) (wide : 2 < U.length)
    (two : 2 ≤ (effective p q).length)
    (yes : Tree b h (fun X => Valid U 2 [p] X ∧ Touch q X)) :
    Solvable b (U.length - 1) 1 (h - 1) := by
  have short := w.shorter (List.filter_sublist ..) two
  have pos : Solve b h U 2 [effective p q] := by
    apply yes.mono
    intro X hx
    obtain ⟨i,ix,ip⟩ := headValid hx
    exact ⟨addValid (tailValid hx) ⟨i,ix,(List.mem_filter.mp ip).1⟩,i,ix,effective_sub ip⟩
  exact (short.compress (d := 1) wide pos).2

private theorem trim_one (w : Family U [p]) (two : 2 ≤ (avoid p q).length)
    (no : Tree b h (fun X => Valid U 2 [p] X ∧ ¬ Touch q X)) :
    Family (avoid U q) [avoid p q] ∧ Solve b h (avoid U q) 2 [avoid p q] := by
  have short := w.shorter (List.filter_sublist ..) two
  refine ⟨short.negative ?_,subSolve (List.Subset.refl _) ?_ (miss no)⟩
  · rintro ⟨i,ir,iq⟩
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at ir
    exact of_decide_eq_true (List.mem_filter.mp ir).2 iq
  · intro s hs
    rw [List.mem_singleton] at hs
    subst s
    exact ⟨_,List.mem_cons_self,(List.filter_sublist ..).subset⟩

private theorem last_five (w : Family U [p]) (wide : 9 ≤ U.length) (five : p.length = 5)
    (t : Solve 0 5 U 2 [p]) : False := by
  obtain ⟨b,q,le,small,no,yes⟩ := ask t
  by_cases two : 2 ≤ (effective p q).length
  · have comp := pair_compress w (by omega) two yes
    have low := previous (by omega) (by omega) comp
    rw [gamma_zero (by decide) (by decide)] at low
    omega
  · have np := sizes p q
    have nu := sizes U q
    have eu := effective_le w.unique q
    obtain ⟨s,t'⟩ := trim_one w (by omega : 2 ≤ (avoid p q).length) no
    exact too_many s (by omega) (by omega) t'


/-- With one large test left, a marked five on fourteen labels rules out
    every second query. Small tests have a hard branch by compression or
    the marked lower bound. Large tests disjoint from the mark either
    leave nine labels on a miss or create too much marked size on a hit. -/
private theorem second_test (w : Family U [p]) (fourteen : U.length = 14)
    (five : p.length = 5) (t : Solve 1 6 U 2 [p]) : False := by
  obtain ⟨b,q,le,small,no,yes⟩ := ask t
  have nu := sizes U q
  rcases small with small | paid
  · by_cases two : 2 ≤ (effective p q).length
    · have comp := pair_compress w (by omega) two yes
      have low := sparse_lower (d := 1) (by omega) (by omega) (comp.weaken le)
      rw [target_le,(zero_through_eight (by decide : 1 ≤ 8)).1] at low
      omega
    · have np := sizes p q
      have eu := effective_le w.unique q
      obtain ⟨s,t'⟩ := trim_one w (by omega : 2 ≤ (avoid p q).length) no
      have low := marked_lower (d := 1) s (by simp; omega)
        (by simp [List.flatten_cons]; omega) (Tree.weaken t' le)
      rw [target_le,(zero_through_eight (by decide : 1 ≤ 8)).1] at low
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.length_cons,
        List.length_nil] at low
      omega
  have zero : b = 0 := by omega
  subst b
  by_cases hit : Touch q p
  · obtain ⟨V,S,f,lv,ls,_,s⟩ := resolve (d := 1) w List.mem_cons_self hit yes
    simp only [List.length_cons,List.length_nil] at ls
    have comp := (f.compress (by omega) s).2
    have low := previous (by omega) (by omega) comp
    rw [gamma_zero (by decide) (by decide)] at low
    omega
  have free : ¬ Touch q [p].flatten := by simpa using hit
  by_cases wide : 9 ≤ (avoid U q).length
  · exact last_five (w.negative free) wide five (miss no)
  have fresh : ¬ Touch (effective U q) [p].flatten := by
    rintro ⟨i,ir,iq⟩
    exact free ⟨i,ir,effective_sub iq⟩
  have nd : (effective U q).Nodup := w.unique.sublist (List.filter_sublist ..)
  have s := w.insert nd (by omega)
    (List.filter_sublist ..).subset fresh
  have pos : Solve 0 5 U 2 [effective U q,p] := by
    apply yes.mono
    intro X hx
    obtain ⟨i,ix,iq⟩ := headValid hx
    exact ⟨tailValid hx,i,ix,effective_sub iq⟩
  have cap := terminal s pos
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append] at cap
  omega

/-- The critical expression gives seven at (14,2), but seven tests
    are impossible under a cap of two large pools. -/
theorem fourteen_lower : ¬ Solvable 2 14 2 7 := by
  intro t
  obtain ⟨b,q,le,small,no,yes⟩ := ask t
  let U := List.range 14
  have nd : U.Nodup := List.nodup_range
  have lu : U.length = 14 := List.length_range
  have nu := sizes U q
  have neg : Solvable b (avoid U q).length 2 6 :=
    (full_iff (nd.sublist (List.filter_sublist ..))).mp (miss no)
  have large : 2 < q.length := by
    apply Nat.lt_of_not_ge
    intro smallq
    have eu := effective_le nd q
    have cut := HHW.down_n_le (by omega : 12 ≤ (avoid U q).length) neg.forget
    have low := Lower.count_le List.nodup_range (Lower.ofSolvable cut)
    change binom (List.range 12).length 2 ≤ 2^6 at low
    rw [List.length_range,show binom 12 2 = 66 by decide +kernel] at low
    omega
  have paid : b ≤ 1 := by omega
  have size : 5 ≤ (effective U q).length := by
    apply Nat.le_of_not_gt
    intro bad
    have low := previous (by omega) (by omega) neg
    rw [gamma_zero (by decide) (by decide)] at low
    omega
  let p := (effective U q).take 5
  have five : p.length = 5 := by unfold p; rw [List.length_take,Nat.min_eq_left size]
  have sub : p.Sublist U := (List.take_sublist ..).trans (List.filter_sublist ..)
  have fam : Family U [p] := by
    refine ⟨nd,by simpa using nd.sublist sub,by simpa using sub.subset,?_⟩
    simpa using (show 2 ≤ p.length by omega)
  have pq : p ⊆ q := (List.take_subset ..).trans effective_sub
  exact second_test fam lu five (Tree.weaken (positive_submark pq yes) paid)

/-- After any six-item miss there are eight items left. Forgetting
    earlier marks, the budget-zero formula gives six further tests. -/
private theorem six_miss (nd : U.Nodup) (fourteen : U.length = 14)
    (nq : q.Nodup) (sub : q ⊆ U) (six : q.length = 6) :
    Tree 0 6 (fun X => Valid U 2 R X ∧ ¬ Touch q X) := by
  have len : (avoid U q).length = 8 := by
    have := avoid_len nd nq sub
    omega
  have t : Solve 0 6 (avoid U q) 2 [] := by
    apply (full_iff (U := avoid U q) (nd.sublist (List.filter_sublist ..))).mpr
    rw [len]
    obtain ⟨k,last⟩ := exists_last 0 1 (by decide)
    exact (last.upper (by decide) (by decide : 1 ≤ 2) (by decide : 2 < 8)).lift (by omega)
  apply Tree.mono t
  rintro X ⟨hx,miss⟩
  exact subValid (noValid hx miss) (List.Subset.refl _) (by simp)

/-- Ask two disjoint six-item pools until the first miss. Two hits
    give independent marks with exactly one defective each. -/
theorem fourteen_upper : Solvable 2 14 2 8 := by
  let U := List.range 14
  have lu : U.length = 14 := List.length_range
  have w : Family U [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  obtain ⟨p,np,sp,lp,fp⟩ := w.free_set (k := 6) (by simp [lu])
  have wp := w.insert np (by omega) sp fp
  obtain ⟨q,nq,sq,lq,fq⟩ := wp.free_set (k := 6) (by simp [lu,lp])
  have wq := wp.insert nq (by omega) sq fq
  have both : Solve 0 6 U 2 [q,p] := by
    have t := sharp_finish (b := 0) wq (by simp [lp,lq])
    simpa [lp,lq] using t
  have second : Solve 1 7 U 2 [p] := by
    refine Tree.ask q (by decide : 0 ≤ 1) (.inr (by decide))
      (six_miss wp.unique lu nq sq lq) ?_
    exact Tree.mono both (fun _ hx => addValid hx.1 hx.2)
  refine Tree.ask p (by decide : 1 ≤ 2) (.inr (by decide)) ?_ ?_
  · exact ((six_miss (R := []) w.unique lu np sp lp).weaken (by decide : 0 ≤ 1)).lift (by decide)
  · exact Tree.mono second (fun _ hx => addValid hx.1 hx.2)

theorem fourteen_iff {h : Nat} : Solvable 2 14 2 h ↔ 8 ≤ h := by
  constructor
  · intro t
    apply Nat.le_of_not_gt
    exact fun lt => fourteen_lower (t.lift (by omega))
  · exact fourteen_upper.lift

theorem fourteen_gap : target 14 0 2 0 (total gamma 2) = 7 ∧
    ¬ Solvable 2 14 2 (target 14 0 2 0 (total gamma 2)) := by
  rw [(zero_through_eight (by decide : 2 ≤ 8)).1]
  exact ⟨rfl,fourteen_lower⟩

#print axioms fourteen_lower
#print axioms fourteen_upper
#print axioms fourteen_iff
#print axioms fourteen_gap

end HHW.Budget.Equal
