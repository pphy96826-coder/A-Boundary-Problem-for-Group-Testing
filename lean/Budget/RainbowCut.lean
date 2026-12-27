import Budget.RainbowCore

/-!
# A source in the cut-dependency relation

A minimal collection without a source must have exactly one outgoing
arc at every vertex. Taking the exclusive-or of its fundamental cuts
then produces a nonconstant cut that no color is forced to cross.
-/

namespace HHW.ExactPairs.Rainbow

variable {κ : Type} {C S : List κ} {R : κ → κ → Prop}

private theorem map_nodup {f : κ → κ} (nd : S.Nodup)
    (inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) : (S.map f).Nodup := by
  induction S with
  | nil => simp
  | cons i l ih =>
    obtain ⟨free,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail (fun j mj k mk => inj j (.tail _ mj) k (.tail _ mk))⟩
    intro m
    obtain ⟨j,mj,eq⟩ := List.mem_map.mp m
    have h := inj j (.tail _ mj) i (.head _) eq
    exact free (h ▸ mj)

private theorem onto {f : κ → κ} (nd : S.Nodup)
    (inside : ∀ i ∈ S, f i ∈ S)
    (inj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) :
    ∀ i ∈ S, ∃ j ∈ S, f j = i := by
  intro i mi
  apply List.mem_map.mp
  apply Classical.byContradiction
  intro no
  have incl : S.map f ⊆ S := by
    intro j mj
    obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mj
    exact inside _ mk
  have gap := (List.nodup_cons.mpr ⟨no,map_nodup nd inj⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨mi,incl⟩)
  simp at gap
  omega

private def Inbound (R : κ → κ → Prop) (S : List κ) :=
  S ≠ [] ∧ ∀ i ∈ S, ∃ j ∈ S, R j i

private theorem minimal_inbound {C : List κ} (nd : C.Nodup) (h : Inbound R C) :
    ∃ S ⊆ C, S.Nodup ∧ Inbound R S ∧
    ∀ V ⊆ S, V.Nodup → V.length < S.length → ¬ Inbound R V := by
  classical
  by_cases shrink : ∃ V ⊆ C, V.Nodup ∧ V.length < C.length ∧ Inbound R V
  · obtain ⟨V,inC,nv,lt,hv⟩ := shrink
    obtain ⟨S,inV,r⟩ := minimal_inbound nv hv
    exact ⟨S,inV.trans inC,r⟩
  exact ⟨C,List.Subset.refl _,nd,h,fun V sub nv lt hv => shrink ⟨V,sub,nv,lt,hv⟩⟩
termination_by C.length

private theorem cycle [DecidableEq κ] (nd : C.Nodup) (h : Inbound R C)
    (irr : ∀ i, ¬ R i i) :
    ∃ S ⊆ C, S.Nodup ∧ S ≠ [] ∧
      ∀ i ∈ S, ∃ j ∈ S, R i j ∧ ∀ k ∈ S, R i k → k=j := by
  classical
  obtain ⟨V,inC,nv,hv,min⟩ := minimal_inbound nd h
  have pick : ∀ i, ∃ j, i ∈ V → j ∈ V ∧ R i j ∧ ∀ k ∈ V, R k j → k=i := by
    intro i
    by_cases mi : i ∈ V
    · obtain ⟨k,mk,e⟩ := hv.2 i mi
      have nk : k ≠ i := by intro h; subst k; exact irr _ e
      have nk' := nv.mem_erase_iff.mpr ⟨nk,mk⟩
      have fail := min (V.erase i) List.erase_subset (nv.erase i) (by
        have := List.length_pos_of_mem mi
        rw [List.length_erase_of_mem mi]; omega)
      have src : ∃ j ∈ V.erase i, ∀ u ∈ V.erase i, ¬ R u j := by
        apply Classical.byContradiction
        intro bad
        refine fail ⟨List.ne_nil_of_mem nk',?_⟩
        intro j mj
        apply Classical.byContradiction
        intro none
        exact bad ⟨j,mj,fun v mv e => none ⟨v,mv,e⟩⟩
      obtain ⟨j,mj,source⟩ := src
      have unique (u : κ) (mu : u ∈ V) (h : R u j) : u=i :=
        Classical.byContradiction (fun ne => source _ (nv.mem_erase_iff.mpr ⟨ne,mu⟩) h)
      have mem := List.erase_subset mj
      obtain ⟨w,mw,hw⟩ := hv.2 j mem
      have eq := unique _ mw hw
      subst w
      exact ⟨j,fun _ => ⟨mem,hw,unique⟩⟩
    exact ⟨i,fun m => False.elim (mi m)⟩
  obtain ⟨f,p⟩ := Classical.axiomOfChoice pick
  have bij := onto (f:=f) nv (fun i m => (p i m).1) (by
    intro i mi j mj eq
    apply (p j mj).2.2 _ mi
    rw [←eq]
    exact (p i mi).2.1)
  refine ⟨V,inC,nv,hv.1,?_⟩
  intro i hi
  refine ⟨f i,(p i hi).1,(p i hi).2.1,?_⟩
  intro k hk arc
  obtain ⟨j,mj,rfl⟩ := bij k hk
  rw [(p j mj).2.2 _ hi arc]

variable {E : κ → Nat → Nat → Prop} {L : List Nat}
  {p : κ → Nat × Nat} {f : κ → Nat → Bool} {i j : κ} {u v : Nat}

private def parity (f : κ → Nat → Bool) (S : List κ) (u : Nat) :=
  S.foldr (fun i z => f i u ^^ z) false

private theorem parity_same (h : ∀ i ∈ S, f i u = f i v) :
    parity f S u = parity f S v := by
  induction S with
  | nil => rfl
  | cons i S ih =>
    change (f i u ^^ parity f S u) = (f i v ^^ parity f S v)
    rw [h i (.head _),ih (fun j m => h j (.tail _ m))]

private theorem parity_take [DecidableEq κ] (mi : i ∈ S) :
    parity f S u = (f i u ^^ parity f (S.erase i) u) := by
  induction S with
  | nil => simp at mi
  | cons j S ih =>
    change (f j u ^^ parity f S u) = _
    by_cases same : j=i
    · subst j
      rw [List.erase_cons_head]
    have m := (List.mem_cons.mp mi).resolve_left (Ne.symm same)
    rw [List.erase_cons_tail (by simpa using same : ¬ (j == i) = true)]
    change _ = (f i u ^^ (f j u ^^ parity f (S.erase i) u))
    rw [ih m,Bool.xor_left_comm]

private theorem parity_one [DecidableEq κ] (nd : S.Nodup) (mi : i ∈ S)
    (ne : f i u ≠ f i v) (other : ∀ j ∈ S, j ≠ i → f j u = f j v) :
    parity f S u ≠ parity f S v := by
  have e : parity f (S.erase i) u = parity f (S.erase i) v :=
    parity_same (fun j m => other j (List.erase_subset m) (nd.mem_erase_iff.mp m).1)
  rw [parity_take mi,parity_take (u:=v) mi,e]
  cases a : f i u <;> cases b : f i v <;> cases parity f (S.erase i) v <;> grind

private theorem parity_two [DecidableEq κ] (nd : S.Nodup) (mi : i ∈ S) (mj : j ∈ S)
    (ij : i ≠ j) (one : f i u ≠ f i v) (two : f j u ≠ f j v)
    (other : ∀ k ∈ S, k ≠ i → k ≠ j → f k u = f k v) :
    parity f S u = parity f S v := by
  have jt := nd.mem_erase_iff.mpr ⟨Ne.symm ij,mj⟩
  have odd := parity_one (nd.erase i) jt two (fun k m nk =>
    other k (List.erase_subset m) (nd.mem_erase_iff.mp m).1 nk)
  rw [parity_take mi,parity_take (u:=v) mi]
  suffices ∀ a b x y : Bool, a ≠ b → x ≠ y → (a ^^ x) = (b ^^ y) from
    this _ _ _ _ one odd
  intro a b x y
  cases a <;> cases b <;> cases x <;> cases y <;> decide

/-- There is a cut crossed by all edges of one color, with every other
    color avoiding that cut. -/
theorem System.source [DecidableEq κ] (s : System E L C) (fine : C ≠ [])
    (pick : ∀ i ∈ C, E i (p i).1 (p i).2)
    (cuts : ∀ i ∈ C, Cross E i (f i) ∧
      ∀ j ∈ C, j ≠ i → f i (p j).1 = f i (p j).2) :
    ∃ i ∈ C, ∀ j ∈ C, j ≠ i → ∀ u v, E j u v → f i u = f i v := by
  classical
  let R (i j : κ) := i ≠ j ∧ ∃ u v, E i u v ∧ f j u ≠ f j v
  apply Classical.byContradiction
  intro bad
  have inc : Inbound R C := by
    refine ⟨fine,?_⟩
    intro i mi
    apply Classical.byContradiction
    intro no
    refine bad ⟨i,mi,?_⟩
    intro j mj diff u v e
    exact Classical.byContradiction (fun h => no ⟨j,mj,diff,u,v,e,h⟩)
  obtain ⟨V,inC,nv,live,succ⟩ := cycle s.colors inc (fun _ h => h.1 rfl)
  obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil V live
  obtain ⟨mu,mv⟩ := s.bound i (inC mi) _ _ (pick i (inC mi))
  have sep : Separates L (parity f V) := by
    refine ⟨_,mu,_,mv,parity_one nv mi ((cuts _ (inC mi)).1 _ _ (pick i (inC mi))) ?_⟩
    exact fun j mj ne => (cuts j (inC mj)).2 _ (inC mi) (Ne.symm ne)
  obtain ⟨j,mj,all⟩ := s.cross sep
  by_cases inside : j ∈ V
  · obtain ⟨k,mk,⟨ne,u,v,e,t⟩,unique⟩ := succ _ inside
    refine all u v e (parity_two nv inside mk ne ((cuts _ mj).1 _ _ e) t ?_)
    intro l ml lj lk
    exact Classical.byContradiction (fun a => lk (unique _ ml ⟨Ne.symm lj,u,v,e,a⟩))
  exact all _ _ (pick j mj) (parity_same fun k mk =>
    (cuts k (inC mk)).2 j mj (fun eq => inside (eq ▸ mk)))

end HHW.ExactPairs.Rainbow
