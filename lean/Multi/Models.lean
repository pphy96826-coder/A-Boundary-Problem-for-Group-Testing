import Multi.Layout

namespace HHW.Clique.Multi

open Lower

variable {a i x : Nat} {U X Y Z W q : List Nat} {w : Nat → Nat}
  {K : Nat → List Nat} {P : List Nat → Prop}

private theorem containing (L : List Nat) : ∃ V : List Nat, V.Nodup ∧ L ⊆ V := by
  induction L with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons i L ih =>
    obtain ⟨V,nv,sub⟩ := ih
    by_cases iv : i ∈ V
    · refine ⟨V,nv,?_⟩
      intro j m
      rcases List.mem_cons.mp m with rfl | h
      · exact iv
      · exact sub h
    · exact ⟨i :: V,List.nodup_cons.mpr ⟨iv,nv⟩,List.cons_subset_cons i sub⟩

private theorem selectors (l : Layout U K w) : ∃ f : Nat → Nat, ∀ i ∈ U, f i ∈ K i := by
  let f := fun i => if hi : i ∈ U then Classical.choose (l.some_member hi) else 0
  refine ⟨f, ?_⟩
  intro i iu
  rw [show f i = Classical.choose (l.some_member iu) by simp [f,iu]]
  exact Classical.choose_spec (l.some_member iu)

/-- Choose independently the possible good member in each block. -/
theorem assign (l : Layout U K w) (X : List Nat)
    (f : Nat → Nat) (sel : ∀ i ∈ U, f i ∈ K i) :
    ∃ Y, Represents U K X Y ∧
      (∀ i ∈ U, ∀ a ∈ K i, a ∈ Y ↔ a ≠ f i ∨ i ∈ X) := by
  classical
  obtain ⟨V,nv,sub⟩ := containing (U.flatMap K)
  let Q := fun a => ∃ i ∈ U, a ∈ K i ∧ (a ≠ f i ∨ i ∈ X)
  let Y := V.filter (fun a => decide (Q a))
  have defn : ∀ i ∈ U, ∀ a ∈ K i, a ∈ Y ↔ a ≠ f i ∨ i ∈ X := by
    intro i iu a ai
    constructor
    · intro ay
      have qa : Q a := of_decide_eq_true (List.mem_filter.mp ay).2
      obtain ⟨j,ju,aj,c⟩ := qa
      exact (l.owner j ju i iu a aj ai) ▸ c
    · intro cond
      exact List.mem_filter.mpr ⟨sub (List.mem_flatMap.mpr ⟨i,iu,ai⟩),
        decide_eq_true (show Q a from ⟨i,iu,ai,cond⟩)⟩
  refine ⟨Y, ⟨List.Pairwise.filter _ nv, ?_, ?_, ?_⟩, defn⟩
  · intro a ay
    have qa : Q a := of_decide_eq_true (List.mem_filter.mp ay).2
    obtain ⟨i,iu,ai,_⟩ := qa
    exact ⟨i,iu,ai⟩
  · intro i iu a ai b bi ne
    by_cases eq : a = f i
    · exact .inr ((defn i iu b bi).mpr (.inl (eq ▸ ne.symm)))
    · exact .inl ((defn i iu a ai).mpr (.inl eq))
  · intro i iu
    constructor
    · intro full
      exact ((defn i iu _ (sel i iu)).mp (full (sel i iu))).resolve_left (fun h => h rfl)
    · exact fun ix a ai => (defn i iu a ai).mpr (.inr ix)

theorem some_realization (l : Layout U K w) (X : List Nat) :
    ∃ Y, Represents U K X Y := by
  obtain ⟨f,sel⟩ := selectors l
  obtain ⟨Y,r,_⟩ := assign l X f sel
  exact ⟨Y,r⟩

private theorem oriented (l : Layout U K w) (X : List Nat) (iu : i ∈ U) (ai : a ∈ K i) :
    ∃ Y, Represents U K X Y ∧ (∀ b ∈ K i, b ∈ Y ↔ b ≠ a ∨ i ∈ X) := by
  obtain ⟨f,sel⟩ := selectors l
  let g := fun j => if j = i then a else f j
  have valid : ∀ j ∈ U, g j ∈ K j := by
    intro j ju
    by_cases e : j = i
    · subst j
      simpa [g] using ai
    · simpa [g,e] using sel j ju
  obtain ⟨Y,r,h⟩ := assign l X g valid
  exact ⟨Y,r,by simpa [g] using h i iu⟩

theorem Layout.second (l : Layout U K w) (iu : i ∈ U) (ai : a ∈ K i)
    (pos : 0 < w i) : ∃ b, b ∈ Multi.shrink K a i := by
  have len := l.size i iu
  have sz : 0 < (Multi.shrink K a i).length := by
    rw [Multi.shrink, List.length_erase_of_mem ai]
    omega
  cases e : Multi.shrink K a i with
  | nil => simp [e] at sz
  | cons b _ => exact ⟨b,.head _⟩

theorem terminal (l : Layout U K w) (inputs : ∀ X, P X → X.Nodup ∧ X ⊆ U)
    (t : Tree 0 (Expanded U K P)) : Plan U w 0 P := by
  refine .done ?_ ?_
  · intro X Z px pz
    obtain ⟨Y,r⟩ := some_realization l X
    obtain ⟨W,s⟩ := some_realization l Z
    have e := Pair.zero_unique t ⟨X,px,r⟩ ⟨Z,pz,s⟩
    obtain ⟨nx,sx⟩ := inputs X px
    obtain ⟨nz,sz⟩ := inputs Z pz
    apply (List.perm_ext_iff_of_nodup nx nz).mpr
    intro i
    constructor
    · intro ix
      have iu := sx ix
      exact (s.status i iu).mp (((r.status i iu).mpr ix).trans e.subset)
    · intro iz
      have iu := sz iz
      exact (r.status i iu).mp (((s.status i iu).mpr iz).trans e.symm.subset)
  · intro i iu pos X px
    obtain ⟨a,ai⟩ := l.some_member iu
    obtain ⟨b,bm⟩ := l.second iu ai pos
    obtain ⟨ne,bi⟩ := (l.nodup i iu).mem_erase_iff.mp bm
    obtain ⟨Y,r,ra⟩ := oriented l X iu ai
    obtain ⟨W,s,sb⟩ := oriented l X iu bi
    have e := Pair.zero_unique t ⟨X,px,r⟩ ⟨X,px,s⟩
    have aw := (sb a ai).mpr (.inl ne.symm)
    exact ((ra a ai).mp (e.mem_iff.mpr aw)).resolve_left (fun h => h rfl)

private theorem status_single (l : Layout U K w) (r : Represents U K X Y)
    (iu : i ∈ U) (free : w i = 0) (ai : a ∈ K i) (ay : a ∈ Y) : i ∈ X := by
  apply (r.status i iu).mp
  obtain ⟨b,eq⟩ := List.length_eq_one_iff.mp (show (K i).length = 1 by rw [l.size i iu, free])
  rw [eq] at ai ⊢
  intro c m
  exact (List.mem_singleton.mp ai).trans (List.mem_singleton.mp m).symm ▸ ay

private theorem include_if_resolved (l : Layout U K w) (r : Represents U K X Y)
    (forced : ∀ i ∈ U, 0 < w i → i ∈ X) : ∀ a ∈ Y, ∃ i ∈ U, i ∈ X ∧ a ∈ K i := by
  intro a ay
  obtain ⟨i,iu,ai⟩ := r.supported a ay
  refine ⟨i,iu,?_,ai⟩
  by_cases pos : 0 < w i
  · exact forced i iu pos
  · exact status_single l r iu (by omega) ai ay

theorem resolved (l : Layout U K w) (one : ∀ X Z, P X → P Z → X.Perm Z)
    (forced : ∀ i ∈ U, 0 < w i → ∀ X, P X → i ∈ X)
    (hy : Expanded U K P Y) (hw : Expanded U K P W) : Y.Perm W := by
  obtain ⟨X,px,r⟩ := hy
  obtain ⟨Z,pz,s⟩ := hw
  have e := one X Z px pz
  apply (List.perm_ext_iff_of_nodup r.nodup s.nodup).mpr
  intro a
  constructor
  · intro ay
    obtain ⟨i,iu,ix,ai⟩ := include_if_resolved l r
      (fun i iu pos => forced i iu pos X px) a ay
    exact (s.status i iu).mpr (e.mem_iff.mp ix) ai
  · intro aw
    obtain ⟨i,iu,iz,ai⟩ := include_if_resolved l s
      (fun i iu pos => forced i iu pos Z pz) a aw
    exact (r.status i iu).mpr (e.mem_iff.mpr iz) ai

/-- Pull a test from the original labels to physical singleton blocks. -/
def physical (U : List Nat) (K : Nat → List Nat) (q : List Nat) : List Nat :=
  (U.filter (fun i => decide (i ∈ q))).flatMap K

theorem physical_touch (l : Layout U K w) (r : Represents U K X Y)
    (sx : X ⊆ U) (free : ∀ i ∈ U, i ∈ q → w i = 0) :
    Touch (physical U K q) Y ↔ Touch q X := by
  constructor
  · rintro ⟨a,ay,m⟩
    obtain ⟨i,im,ai⟩ := List.mem_flatMap.mp m
    obtain ⟨iu,eq⟩ := List.mem_filter.mp im
    have iq := of_decide_eq_true eq
    exact ⟨i,status_single l r iu (free i iu iq) ai ay,iq⟩
  · rintro ⟨i,ix,iq⟩
    have iu := sx ix
    obtain ⟨a,ai⟩ := l.some_member iu
    exact ⟨a,(r.status i iu).mpr ix ai,
      List.mem_flatMap.mpr ⟨i,List.mem_filter.mpr ⟨iu,decide_eq_true iq⟩,ai⟩⟩

/-- Read a physical test as a set of labels. -/
def labels (U : List Nat) (K : Nat → List Nat) (q : List Nat) : List Nat :=
  U.filter (fun i => (K i).any (fun a => a ∈ q))

theorem contains_label : i ∈ labels U K q ↔ i ∈ U ∧ Touch q (K i) := by
  simp [labels,List.any_eq_true,Touch]

theorem labels_touch (l : Layout U K w) (r : Represents U K X Y)
    (free : ∀ i ∈ U, Touch q (K i) → w i = 0) :
    Touch q Y ↔ Touch (labels U K q) X := by
  constructor
  · rintro ⟨a,ay,aq⟩
    obtain ⟨i,iu,ai⟩ := r.supported a ay
    have hit : Touch q (K i) := ⟨a,ai,aq⟩
    exact ⟨i,status_single l r iu (free i iu hit) ai ay,contains_label.mpr ⟨iu,hit⟩⟩
  · rintro ⟨i,ix,im⟩
    obtain ⟨iu,a,ai,aq⟩ := contains_label.mp im
    exact ⟨a,(r.status i iu).mpr ix ai,aq⟩

end HHW.Clique.Multi
