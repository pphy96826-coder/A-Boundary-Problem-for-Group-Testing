import Multi.Price
import Clique.Upper

/-! Simultaneous replacement of labels by disjoint nonempty cliques. -/

namespace HHW.Clique.Multi

open Lower

variable {a b i j x : Nat} {U X Y Z : List Nat} {w : Nat → Nat}
  {K : Nat → List Nat} {P : List Nat → Prop}

/-- Each label i is assigned a private block K(i) with w(i)+1 members. -/
structure Layout (U : List Nat) (K : Nat → List Nat) (w : Nat → Nat) : Prop where
  ground : U.Nodup
  nodup : ∀ i ∈ U, (K i).Nodup
  size : ∀ i ∈ U, (K i).length = w i + 1
  owner : ∀ i ∈ U, ∀ j ∈ U, ∀ a ∈ K i, a ∈ K j → i = j

/-- The physical input Y encodes X. Every block has at most one good
    member and is entirely defective exactly for labels belonging to X. -/
structure Represents (U : List Nat) (K : Nat → List Nat) (X Y : List Nat) : Prop where
  nodup : Y.Nodup
  supported : ∀ a ∈ Y, ∃ i ∈ U, a ∈ K i
  clique : ∀ i ∈ U, OneGood (K i) Y
  status : ∀ i ∈ U, K i ⊆ Y ↔ i ∈ X

def Expanded (U : List Nat) (K : Nat → List Nat) (P : List Nat → Prop) (Y : List Nat) : Prop :=
  ∃ X, P X ∧ Represents U K X Y

/-- Only one of the disjoint blocks can contain the deleted label. -/
def shrink (K : Nat → List Nat) (a i : Nat) : List Nat := (K i).erase a

theorem Layout.some_member (l : Layout U K w) (iu : i ∈ U) : ∃ a, a ∈ K i := by
  have len := l.size i iu
  cases e : K i with
  | nil => simp [e] at len
  | cons a _ => exact ⟨a,.head _⟩

theorem Layout.shrink (l : Layout U K w) (xu : x ∈ U) (pos : 0 < w x) (ax : a ∈ K x) :
    Layout U (shrink K a) (lowerPrice w x) := by
  refine ⟨l.ground, fun i iu => (l.nodup i iu).erase _, ?_, ?_⟩
  · intro i iu
    unfold Multi.shrink lowerPrice
    by_cases eq : i = x
    · subst i
      rw [if_pos rfl, List.length_erase_of_mem ax, l.size x xu]
      omega
    · have ne : a ∉ K i := fun ai => eq (l.owner i iu x xu a ai ax)
      rw [if_neg eq, List.erase_of_not_mem ne, l.size i iu]
  · exact fun i iu j ju b bi bj =>
      l.owner i iu j ju b (List.erase_subset bi) (List.erase_subset bj)

theorem Represents.add (l : Layout U K w) (r : Represents U (shrink K a) X Y)
    (xu : x ∈ U) (ax : a ∈ K x) : Represents U K X (a :: Y) := by
  have out : a ∉ Y := by
    intro ay
    obtain ⟨i,iu,ai⟩ := r.supported a ay
    exact (l.nodup i iu).not_mem_erase ai
  refine ⟨List.nodup_cons.mpr ⟨out,r.nodup⟩, ?_, ?_, ?_⟩
  · intro b by'
    rcases List.mem_cons.mp by' with rfl | m
    · exact ⟨x,xu,ax⟩
    · obtain ⟨i,iu,bi⟩ := r.supported b m
      exact ⟨i,iu,List.erase_subset bi⟩
  · intro i iu b bi c ci ne
    by_cases ba : b = a
    · exact .inl (List.mem_cons.mpr (.inl ba))
    by_cases ca : c = a
    · exact .inr (List.mem_cons.mpr (.inl ca))
    have nr := l.nodup i iu
    exact (r.clique i iu b (nr.mem_erase_iff.mpr ⟨ba,bi⟩)
      c (nr.mem_erase_iff.mpr ⟨ca,ci⟩) ne).imp (fun m => .tail _ m) (fun m => .tail _ m)
  · intro i iu
    rw [← r.status i iu]
    constructor
    · intro sub b bm
      obtain ⟨ne, bi⟩ := (l.nodup i iu).mem_erase_iff.mp bm
      exact (List.mem_cons.mp (sub bi)).resolve_left ne
    · intro sub b bi
      by_cases ba : b = a
      · exact List.mem_cons.mpr (.inl ba)
      · exact .tail _ (sub ((l.nodup i iu).mem_erase_iff.mpr ⟨ba,bi⟩))

theorem Represents.drop_bad (l : Layout U K w) (r : Represents U K X Y)
    (ay : a ∈ Y) : Represents U (shrink K a) X (Y.erase a) := by
  refine ⟨r.nodup.erase _, ?_, ?_, ?_⟩
  · intro b bm
    obtain ⟨ne, by'⟩ := r.nodup.mem_erase_iff.mp bm
    obtain ⟨i,iu,bi⟩ := r.supported b by'
    exact ⟨i,iu,(l.nodup i iu).mem_erase_iff.mpr ⟨ne,bi⟩⟩
  · intro i iu b bm c cm ne
    obtain ⟨ba,bi⟩ := (l.nodup i iu).mem_erase_iff.mp bm
    obtain ⟨ca,ci⟩ := (l.nodup i iu).mem_erase_iff.mp cm
    exact (r.clique i iu b bi c ci ne).imp
      (fun m => r.nodup.mem_erase_iff.mpr ⟨ba,m⟩)
      (fun m => r.nodup.mem_erase_iff.mpr ⟨ca,m⟩)
  · intro i iu
    rw [← r.status i iu]
    constructor
    · intro sub b bi
      by_cases ba : b = a
      · exact ba.symm ▸ ay
      · exact List.erase_subset (sub ((l.nodup i iu).mem_erase_iff.mpr ⟨ba,bi⟩))
    · intro sub b bm
      obtain ⟨ne, bi⟩ := (l.nodup i iu).mem_erase_iff.mp bm
      exact r.nodup.mem_erase_iff.mpr ⟨ne,sub bi⟩

/-- After a negative test of a, all other members of its block are
    defective. Fix one of them as the good representative in the smaller
    problem. This merely erases its label from the simulated input. -/
theorem Represents.drop_good (l : Layout U K w) (r : Represents U K X Y)
    (xu : x ∈ U) (ax : a ∈ K x) (bx : b ∈ shrink K a x) (ay : a ∉ Y) :
    b ∈ Y ∧ Represents U (shrink K a) X (Y.erase b) := by
  have full : shrink K a x ⊆ Y := by
    intro c cm
    obtain ⟨ca,cx⟩ := (l.nodup x xu).mem_erase_iff.mp cm
    exact (r.clique x xu c cx a ax ca).resolve_right ay
  have bmem : b ∈ K x := List.erase_subset bx
  have unaffected : ∀ i ∈ U, i ≠ x → b ∉ K i :=
    fun i iu ne bi => ne (l.owner i iu x xu b bi bmem)
  refine ⟨full bx, r.nodup.erase _, ?_, ?_, ?_⟩
  · intro c cm
    have cy := List.erase_subset cm
    have ca : c ≠ a := fun e => ay (e ▸ cy)
    obtain ⟨i,iu,ci⟩ := r.supported c cy
    exact ⟨i,iu,(l.nodup i iu).mem_erase_iff.mpr ⟨ca,ci⟩⟩
  · intro i iu j jm k km ne
    by_cases eq : i = x
    · subst i
      by_cases jb : j = b
      · exact .inr (r.nodup.mem_erase_iff.mpr ⟨jb ▸ ne.symm,full km⟩)
      · exact .inl (r.nodup.mem_erase_iff.mpr ⟨jb,full jm⟩)
    · have ji : j ∈ K i := List.erase_subset jm
      have ki : k ∈ K i := List.erase_subset km
      have jb : j ≠ b := fun e => unaffected i iu eq (e ▸ ji)
      have kb : k ≠ b := fun e => unaffected i iu eq (e ▸ ki)
      exact (r.clique i iu j ji k ki ne).imp
        (fun m => r.nodup.mem_erase_iff.mpr ⟨jb,m⟩)
        (fun m => r.nodup.mem_erase_iff.mpr ⟨kb,m⟩)
  · intro i iu
    rw [← r.status i iu]
    by_cases eq : i = x
    · subst i
      exact iff_of_false (fun sub => r.nodup.not_mem_erase (sub bx)) (fun sub => ay (sub ax))
    · have out : a ∉ K i := fun ai => eq (l.owner i iu x xu a ai ax)
      rw [shrink, List.erase_of_not_mem out]
      constructor
      · exact fun sub _ ci => List.erase_subset (sub ci)
      · intro sub c ci
        have cb : c ≠ b := fun e => unaffected i iu eq (e ▸ ci)
        exact r.nodup.mem_erase_iff.mpr ⟨cb,sub ci⟩

end HHW.Clique.Multi
