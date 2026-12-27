import Budget.RainbowClean
import Budget.RainbowLengths
import Budget.RainbowAssignMatch
import Budget.RainbowRetain
import Budget.RainbowPalette

/-!
# Assembling the private-color contradiction

The reduced colors are disjoint in the earlier graph. When the split
color is removed the intact color may be restored in full. Both
systems use the original independent-set budget.
-/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (degree neighbours)
open Near (Between Separated)

variable {n g d q ρ B : Nat} {t : Frame n g} {s : Input t d q ρ}
  {M I J H : Labels} {R : Groups}

private theorem between_cons {G : Graph.Edges} (all : Between G R)
    (outside : Separated G H R.flatten) : Between G (H::R) := by
  intro X m Y k diff u um v vm e
  rcases List.mem_cons.mp m with rfl | j <;> rcases List.mem_cons.mp k with rfl | r
  · exact diff rfl
  · exact outside _ um _ (group_mem r vm) e
  · exact outside _ vm _ (group_mem j um) (adj_symm e)
  exact all _ j _ r diff _ um _ vm e

private theorem scene_core (s : Input t d q ρ)
    (nd : R.flatten.Nodup) (host : R.flatten ⊆ t.Y)
    (many : ∀ H ∈ R, 2 ≤ H.length)
    (max : ∀ i ∈ R.flatten, degree t.G t.L i ≤ 2) (apart : Between t.G R) :
    Scene t.G (contacts t.G t.L) t.L R := by
  have d := t.initial.2.2.subset (List.Subset.refl _) host
  refine ⟨⟨d.nd t.initial.1 nd,many,?_⟩,t.loopless,t.labels,
    fun _ _ _ m => (mem_contacts.mp m).2,fun _ _ _ m e => mem_contacts.mpr ⟨e,m⟩,apart⟩
  intro i m
  have lo := s.isolated.live (host m)
  have hi : (contacts t.G t.L i).length ≤ 2 := max _ m
  cases eq : contacts t.G t.L i with
  | nil => simp [eq] at lo
  | cons x rest =>
    cases rest with
    | nil => exact .inl ⟨x,rfl⟩
    | cons y l =>
      rw [eq,List.length_cons,List.length_cons] at hi
      have := List.length_eq_zero_iff.mp (show l.length=0 by omega)
      exact .inr ⟨x,y,by rw [this]⟩

namespace Assigned
variable (a : Assigned s M R I J B)
include a

private theorem center_outside :
    Separated t.G (a.head++J) a.A.flatten := by
  intro i mi j mj e
  obtain ⟨D,d,y⟩ := List.mem_flatten.mp mj
  obtain ⟨H,h,rfl⟩ := List.mem_map.mp d
  have fresh : a.z ∉ a.F H :=
    fun hit => a.leaf_clean.1 (group_mem (List.mem_map_of_mem h) hit)
  rcases (a.group_mem_iff.mp y).1 with good | leaf
  · have jm := group_mem h (mem_meet.mp (mem_good.mp good).1).1
    rcases List.mem_append.mp mi with mh | right
    · rcases a.head_mem.mp mh with left | ⟨rfl,_⟩
      · exact a.plan.certified.hinge.outside _ (a.leftsub left) _ jm e
      have z := mem_contacts.mpr ⟨adj_symm e,a.mem⟩
      rw [a.mates _ h _ good] at z
      exact fresh z
    exact a.plan.certified.hinge.outside _ (a.rightsub right) _ jm e
  have jz := a.leaf_in h leaf
  have contact := mem_contacts.mpr ⟨e,jz⟩
  rcases List.mem_append.mp mi with mh | right
  · rcases a.head_mem.mp mh with left | ⟨rfl,_⟩
    · rw [a.left _ left] at contact
      exact fresh (List.mem_singleton.mp contact ▸ leaf)
    exact t.stable _ (mem_meet.mp a.mem).1 _ (mem_meet.mp jz).1 e
  rw [a.right _ right] at contact
  contradiction

private theorem no_cross : Separated t.G a.head a.interior := by
  intro i m j k e
  obtain ⟨mj,free⟩ := mem_minus.mp k
  rcases a.head_mem.mp m with mi | ⟨rfl,_⟩
  · exact free (List.mem_append_right _ (Near.mem_frontier.mpr ⟨mj,i,mi,e⟩))
  have hit := mem_contacts.mpr ⟨adj_symm e,a.mem⟩
  rw [a.right _ mj] at hit
  contradiction

private theorem large : ∀ X ∈ a.A, q/2+1 ≤ X.length := by
  intro X h
  obtain ⟨D,m,rfl⟩ := List.mem_map.mp h
  exact a.room _ m

private theorem restored_sub : (J::a.A).flatten ⊆ t.Y :=
  fun _ m => a.collected.2 (List.mem_append_right _ m)

private theorem reduced_sublist :
    (a.head::a.interior::a.A).flatten.Sublist (a.head::J::a.A).flatten := by
  have small : a.interior.Sublist J := List.filter_sublist ..
  simp only [List.flatten_cons]
  exact (small.append_right _).append_left _

private theorem reduced_sub : (a.head::a.interior::a.A).flatten ⊆ t.Y :=
  a.reduced_sublist.subset.trans a.collected.2

private theorem kept_degree {i : Nat} (m : i ∈ (a.head::J::a.A).flatten)
    (kept : i ∉ s.drop) : degree t.G t.L i ≤ 2 :=
  Nat.le_of_not_gt fun large => kept (List.mem_append_left _
    (List.mem_filter.mpr ⟨a.collected.2 m,decide_eq_true large⟩))

private theorem max_degree :
    ∀ i ∈ (a.head::J::a.A).flatten, degree t.G t.L i ≤ 2 := by
  intro i m
  rcases List.mem_append.mp m with left | right
  · rcases a.head_mem.mp left with mi | ⟨rfl,kept⟩
    · obtain ⟨u,_,eq⟩ := a.single i mi
      change (contacts t.G t.L i).length ≤ 2
      simp [eq]
    exact a.kept_degree m kept
  rcases List.mem_append.mp right with mj | ma
  · exact Nat.le_of_eq (a.both _ mj).2
  exact a.kept_degree m (a.ordinary_live _ ma)

private theorem reduced_scene :
    Scene t.G (contacts t.G t.L) t.L (a.head::a.interior::a.A) := by
  apply scene_core s (a.collected.1.sublist a.reduced_sublist) a.reduced_sub
  · intro X m
    rcases List.mem_cons.mp m with rfl | m
    · exact a.head_len
    rcases List.mem_cons.mp m with rfl | m
    · exact a.interior_len
    have := a.large X m
    have := s.hq
    omega
  · exact fun _ m => a.max_degree _ (a.reduced_sublist.subset m)
  apply between_cons (between_cons a.ordinary_sep ?_)
  · intro i m j k
    rcases List.mem_append.mp k with h | p
    · exact a.no_cross i m _ h
    exact a.center_outside _ (List.mem_append_left _ m) j p
  intro j m i k
  exact a.center_outside _ (List.mem_append_right _ (mem_minus.mp m).1) i k

private theorem restored_scene : Scene t.G (contacts t.G t.L) t.L (J::a.A) := by
  have nd := (nodup_split (show (a.head++(J::a.A).flatten).Nodup from a.collected.1)).2.1
  apply scene_core s nd a.restored_sub
  · intro X m
    rcases List.mem_cons.mp m with rfl | m
    · have := a.plan.jlen
      omega
    have := a.large X m
    have := s.hq
    omega
  · exact fun _ m => a.max_degree _ (List.mem_append_right _ m)
  exact between_cons a.ordinary_sep
    (fun _ m => a.center_outside _ (List.mem_append_right _ m))

theorem impossible : False := by
  have safe : ∀ j ∈ J, ∃ i ∈ I, j ∉ neighbours i t.G := by
    obtain ⟨i,mi,free⟩ := a.plan.freshL
    exact fun j m => ⟨i,mi,free j m⟩
  have p : Palette s := {
    H := a.head, I := I, J := J, J₀ := a.interior, A := a.A, V := a.choices,
    z := a.z, f := a.f, B := B, few := a.plan.small, zmem := a.mem,
    zfresh := fun m => a.zfresh (a.leftsub m),
    head := by unfold head; split <;> simp,
    choose := (List.filter_sublist ..).subset,
    vclean := List.Pairwise.filter _ a.clean.1, live := a.choice_live,
    enough := a.enough, intact := (List.filter_sublist ..).subset,
    large := a.plan.jlen, ordinary := a.large,
    extra := by
      intro gone X m
      obtain ⟨D,d,rfl⟩ := List.mem_map.mp m
      exact a.extra gone _ d,
    reduced := a.reduced_scene, restored := a.restored_scene,
    colors := by simp only [A,List.length_cons,List.length_map,t.firstLabels,
      ← a.plan.certified.hinge.count],
    early := a.reduced_sub, original := a.restored_sub, marked := a.marked,
    margin := a.margin, disjoint := a.clean.2.2,
    safe := by
      intro i mi j mj e
      obtain ⟨il,out⟩ := mem_minus.mp mi
      exact out (Near.mem_frontier.mpr ⟨il,j,mj,adj_symm e⟩),
    single := a.single, both := a.both, side := a.side, matchP := a.matchP a.room safe }
  exact p.impossible

#print axioms impossible

end Assigned

end HHW.ExactPairs.Rainbow.Terminal
