import Budget.ExtraScan

/-!
# A final large test attaining the capacity bound

Choose tails of length l in the distinguished group and l+1 in
the others. One query asks the union of the remaining prefixes.
-/

namespace HHW.Budget.Extra

open Equal
open Lower (Touch Valid)

variable {l d h : Nat} {U X a b p : List Nat} {R S : List (List Nat)} {G : Cuts}

theorem choose_cuts (long : ∀ p ∈ R, l+1 ≤ p.length) :
    ∃ G : Cuts, blocks G=R ∧ HasTails l G ∧ reserve G ≤ 2*R.length ∧
      (backs G).length=R.length := by
  induction R with
  | nil => exact ⟨[],rfl,by simp [HasTails,backs],by simp [reserve],rfl⟩
  | cons p R ih =>
    obtain ⟨G,e,s,le,n⟩ := ih (fun r hr => long _ (.tail _ hr))
    have big := long p List.mem_cons_self
    let k := p.length-(l+1)
    refine ⟨(p.take k,p.drop k)::G,?_,?_,?_,?_⟩
    · rw [blocks,List.take_append_drop,e]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | old
      · rw [List.length_drop]
        unfold k
        omega
      exact s q old
    · rw [reserve,List.length_cons]
      omega
    · rw [backs,List.length_cons,n,List.length_cons]

theorem sub_back (G : Cuts) : (backs G).flatten.Sublist (blocks G).flatten := by
  induction G with
  | nil => exact .refl _
  | cons c G ih =>
    obtain ⟨p,t⟩ := c
    rw [backs,blocks,List.flatten_cons,List.flatten_cons]
    exact (by simp : t.Sublist (p++t)).append ih

theorem back_valid (hx : Valid U d (blocks G) X) (miss : ¬Touch (fronts G) X) :
    Valid U d (backs G) X := by
  induction G with
  | nil => exact hx
  | cons c G ih =>
    obtain ⟨p,t⟩ := c
    rw [fronts,touch_append] at miss
    have good := ih (tailValid hx) (fun hit => miss (.inr hit))
    exact addValid good (touch_append.mp (headValid hx) |>.resolve_left (fun hit => miss (.inl hit)))

theorem negative_prefix (w : Family U ((a++b)::blocks G)) (size : 4 ≤ l)
    (len : b.length=l) (tails : HasTails l G) (same : (backs G).length = (blocks G).length)
    (room : l+(l+1)*(blocks G).length ≤ 2*h) :
    Tree 0 h (fun X => Valid U ((a++b)::blocks G).length ((a++b)::blocks G) X ∧
      ¬Touch (offers a G) X) := by
  have lo : LowerSize (b::backs G) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · omega
    have := tails p old
    omega
  have sub : (b::backs G).flatten.Sublist ((a++b)::blocks G).flatten := by
    rw [List.flatten_cons,List.flatten_cons]
    exact (by simp : b.Sublist (a++b)).append (sub_back G)
  have fam : Family U (b::backs G) :=
    ⟨w.unique,w.apart.sublist sub, sub.subset.trans w.sub,
      fun p hp => Nat.le_trans (by decide : 2 ≤ 4) (lo p hp)⟩
  have t := sharp_finish (b := 0) fam lo
  have bound := sum_high (k := l+1) (R := backs G) (fun p hp => Nat.le_of_eq (tails p hp))
  have cap : ((b::backs G).flatten.length+1)/2 ≤ h := by
    rw [List.flatten_cons,List.length_append]
    rw [same] at bound
    omega
  apply Tree.mono (Tree.lift t cap)
  rintro X ⟨hx,miss⟩
  rw [offers,touch_append] at miss
  rw [List.length_cons,same]
  exact addValid (back_valid (tailValid hx) (fun hit => miss (.inr hit)))
    ((touch_append.mp (headValid hx)).resolve_left (fun hit => miss (.inl hit)))

theorem final_upper (w : Family U R) (size : 4 ≤ l)
    (long : ∀ p ∈ R, l+2*R.length+6 ≤ p.length)
    (coverage : (R.length+1)*l+R.length ≤ R.flatten.length+1)
    (room : R.flatten.length+2 ≤ 2*h+l) :
    Solve 1 h U (0+R.length) R := by
  cases R with
  | nil => simp at coverage; omega
  | cons p R =>
    have psize := long p List.mem_cons_self
    rw [List.length_cons] at psize coverage
    have tail : ∀ q ∈ R, l+1 ≤ q.length := by
      intro q hq
      have := long q (.tail _ hq)
      omega
    obtain ⟨G,e,tails,le,n⟩ := choose_cuts tail
    obtain ⟨a,b,rfl,len⟩ : ∃ a b, p=a++b ∧ b.length=l := by
      exact ⟨p.take (p.length-l),p.drop (p.length-l),(List.take_append_drop _ _).symm,
        by rw [List.length_drop]; omega⟩
    rw [List.length_append] at psize
    subst R
    have height : 1 ≤ h := by
      rw [List.flatten_cons,List.length_append,List.length_append] at room
      omega
    have wf : Family U (layout a b G []) := by simpa [layout] using w
    have cap : (layout a b G []).flatten.length ≤ 2*(h-1)+l := by
      rw [layout,List.append_nil]
      omega
    have pos := prefix_tree size tails (by simp [LowerSize]) len (by omega) wf cap
    rw [layout,List.append_nil] at pos
    have neg := negative_prefix (h := h-1) w size len tails n (by
      have eq : ((blocks G).length+1+1)*l+((blocks G).length+1) =
          l+(l+1)*(blocks G).length+l+1 := by grind
      omega)
    rw [show h=h-1+1 by omega,Nat.zero_add]
    exact Tree.ask (offers a G) (by decide : 0 ≤ 1) (.inr (by decide)) neg pos

#print axioms prefix_tree
#print axioms final_upper

end HHW.Budget.Extra
