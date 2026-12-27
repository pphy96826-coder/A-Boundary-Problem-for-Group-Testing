import Budget.RainbowCut

/-!
# Binary hierarchy theorem for rainbow spanning trees

The proof uses counting in the two sides of a source cut. In particular,
it permits repeated edge choices of one color, as needed for counting
distinct labels that have the same two neighbors.
-/

namespace HHW.ExactPairs.Rainbow

variable {κ : Type} {E : κ → Nat → Nat → Prop} {L : List Nat} {C : List κ}

theorem Hierarchy.size (t : Hierarchy E L C) : C.length+1=L.length := by
  induction t with
  | leaf u => rfl
  | node i a b _ _ _ ihl ihr =>
    have al := a.length_eq
    have bl := b.length_eq
    simp only [List.length_cons,List.length_append] at al bl
    omega

theorem Hierarchy.bound (t : Hierarchy E L C) :
    ∀ i ∈ C, ∀ u v, E i u v → u ∈ L ∧ v ∈ L := by
  induction t with
  | leaf u => simp
  | @node L C i l r a b vl vc across ta tb ihl ihr =>
    intro j mj u v e
    rw [vl.mem_iff,vl.mem_iff]
    rcases List.mem_cons.mp (vc.subset mj) with rfl | tail
    · rcases across u v e with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [x,y]
    rcases List.mem_append.mp tail with ma | mb
    · obtain ⟨x,y⟩ := ihl j ma _ _ e
      simp [x,y]
    obtain ⟨x,y⟩ := ihr j mb _ _ e
    simp [x,y]

private theorem restrict (s : System E L C)
    {l r : List Nat} {a b : List κ}
    (nl : l.Nodup) (ll : l ⊆ L) (na : a.Nodup) (ac : a ⊆ C)
    (nr : r.Nodup) (rr : r ⊆ L) (nb : b.Nodup) (bc : b ⊆ C)
    (right : ∀ i ∈ b, ∃ u ∈ r, ∃ v ∈ r, E i u v)
    (sep : ∀ i ∈ a, i ∉ b)
    (side : ∀ i ∈ a, ∀ u v, E i u v →
      (u ∈ l ∧ v ∈ l) ∨ (u ∈ r ∧ v ∈ r))
    (size : a.length+1=l.length) (other : b.length+1=r.length) :
    System E l a := by
  refine ⟨nl,na,size,fun i mi => s.live i (ac mi),?_,?_⟩
  · intro i mi u v e
    rcases side i mi u v e with pos | ⟨mu,mv⟩
    · exact pos
    have rn : r ≠ [] := List.length_pos_iff.mp (by omega)
    have bad := s.forest _ nr rr rn (i::b) (List.nodup_cons.mpr ⟨sep i mi,nb⟩)
      (List.cons_subset.mpr ⟨ac mi,bc⟩) (by
        intro j mj
        rcases List.mem_cons.mp mj with rfl | m
        · exact ⟨u,mu,v,mv,e⟩
        exact right j m)
    simp only [List.length_cons] at bad
    omega
  intro V nd sub live U nu subU inside
  exact s.forest V nd (sub.trans ll) live U nu (subU.trans ac) inside

theorem System.divide [DecidableEq κ] (s : System E L C) (many : C ≠ []) :
    ∃ (i : κ) (l r : List Nat) (a b : List κ),
      L.Perm (l++r) ∧ C.Perm (i::(a++b)) ∧
      (∀ u v, E i u v → (u ∈ l ∧ v ∈ r) ∨ (u ∈ r ∧ v ∈ l)) ∧
      System E l a ∧ System E r b := by
  obtain ⟨p,pick⟩ := s.available
  obtain ⟨f,cuts⟩ := s.cuts pick
  obtain ⟨i,mi,nocross⟩ := s.source many pick cuts
  let g := f i
  let q := fun j => g (p j).1
  let l := L.filter g
  let r := L.filter (fun u => !(g u))
  let a := (C.erase i).filter q
  let b := (C.erase i).filter (fun j => !(q j))
  have pl : L.Perm (l++r) := (List.filter_append_perm _ _).symm
  have pc : C.Perm (i::(a++b)) := (List.perm_cons_erase mi).trans
    (List.Perm.cons _ (List.filter_append_perm _ _).symm)
  have nl : l.Nodup := List.Pairwise.filter _ s.labels
  have nr : r.Nodup := List.Pairwise.filter _ s.labels
  have na : a.Nodup := List.Pairwise.filter _ (s.colors.erase i)
  have nb : b.Nodup := List.Pairwise.filter _ (s.colors.erase i)
  have ll : l ⊆ L := (List.filter_sublist ..).subset
  have rr : r ⊆ L := (List.filter_sublist ..).subset
  have a0 : a ⊆ C.erase i := (List.filter_sublist ..).subset
  have b0 : b ⊆ C.erase i := (List.filter_sublist ..).subset
  have ac : a ⊆ C := a0.trans List.erase_subset
  have bc : b ⊆ C := b0.trans List.erase_subset
  have cut (u v : Nat) (e : E i u v) :
      (u ∈ l ∧ v ∈ r) ∨ (u ∈ r ∧ v ∈ l) := by
    have w : g u ≠ g v := (cuts _ mi).1 _ _ e
    obtain ⟨x,y⟩ := s.bound i mi _ _ e
    cases hu : g u <;> cases hv : g v <;> simp [l,r,hu,hv,x,y] <;> grind
  have non : l ≠ [] ∧ r ≠ [] := by
    obtain ⟨u,v,e⟩ := s.live i mi
    rcases cut u v e with ⟨x,y⟩ | ⟨x,y⟩
    · exact ⟨List.ne_nil_of_mem x,List.ne_nil_of_mem y⟩
    exact ⟨List.ne_nil_of_mem y,List.ne_nil_of_mem x⟩
  have uncut (j : κ) (mj : j ∈ C.erase i) (u v : Nat) (e : E j u v) :
      (u ∈ l ∧ v ∈ l) ∨ (u ∈ r ∧ v ∈ r) := by
    obtain ⟨ne,m⟩ := s.colors.mem_erase_iff.mp mj
    have w : g u = g v := nocross j m ne u v e
    obtain ⟨x,y⟩ := s.bound j m _ _ e
    cases hu : g u <;> simp [l,r,←w,hu,x,y]
  have left (j : κ) (mj : j ∈ a) : ∃ u ∈ l, ∃ v ∈ l, E j u v := by
    have h := pick j (ac mj)
    rcases uncut _ (a0 mj) _ _ h with ⟨x,y⟩ | ⟨x,_⟩
    · exact ⟨_,x,_,y,h⟩
    have ex : g (p j).1 = true := (List.mem_filter.mp mj).2
    simp [r,ex] at x
  have right (j : κ) (mj : j ∈ b) : ∃ u ∈ r, ∃ v ∈ r, E j u v := by
    have h := pick j (bc mj)
    rcases uncut _ (b0 mj) _ _ h with ⟨x,_⟩ | ⟨x,y⟩
    · have ex : g (p j).1 = true := (List.mem_filter.mp x).2
      have contra := (List.mem_filter.mp mj).2
      simp [q,ex] at contra
    exact ⟨_,x,_,y,h⟩
  have ab (j : κ) (ma : j ∈ a) (mb : j ∈ b) : False := by
    have h : q j = true := (List.mem_filter.mp ma).2
    have e := (List.mem_filter.mp mb).2
    simp [h] at e
  have hp := pl.length_eq
  have hc := pc.length_eq
  simp only [List.length_append,List.length_cons] at hp hc
  have al := s.forest l nl ll non.1 a na ac left
  have br := s.forest r nr rr non.2 b nb bc right
  have balance := s.size
  refine ⟨i,l,r,a,b,pl,pc,cut,?_,?_⟩
  · exact restrict s nl ll na ac nr rr nb bc right ab
      (fun j m => uncut j (a0 m)) (by omega) (by omega)
  exact restrict s nr rr nb bc nl ll na ac left (fun j m n => ab _ n m)
    (fun j m u v e => (uncut j (b0 m) u v e).symm) (by omega) (by omega)

/-- Every full-rank system of colored forests admits a binary hierarchy. -/
theorem System.hierarchy [DecidableEq κ] {L : List Nat} {C : List κ}
    (s : System E L C) : Hierarchy E L C := by
  by_cases base : C = []
  · subst C
    have size : L.length=1 := s.size.symm
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp size
    exact .leaf _
  obtain ⟨i,l,r,a,b,pl,pc,cut,left,right⟩ := s.divide base
  exact .node i pl pc cut (System.hierarchy left) (System.hierarchy right)
termination_by C.length
decreasing_by all_goals have sz := pc.length_eq; simp only [List.length_cons,List.length_append] at sz; omega

#print axioms System.hierarchy

end HHW.ExactPairs.Rainbow
