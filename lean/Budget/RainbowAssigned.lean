import Budget.RainbowColor
import Budget.RainbowPlanExtract
import Budget.RainbowPick

/-! # Assigning the covered leaves before deleting exceptional vertices -/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (degree neighbours)

variable {n g d q ρ B : Nat} {t : Frame n g} {s : Input t d q ρ}
  {M I J : Labels} {R : Groups}

def Input.drop (s : Input t d q ρ) :=
  t.heavy ++ minus s.T (priv (contacts t.G t.L) t.Y)

structure Assigned (s : Input t d q ρ) (M : Labels) (R : Groups) (I J : Labels)
    (B : Nat) where
  plan : Split s M R I J B
  z : Nat
  F : Labels → Labels
  mem : z ∈ t.Z
  left : ∀ i ∈ I, contacts t.G t.Z i=[z]
  single : ∀ i ∈ I, ∃ a ∈ t.P, contacts t.G t.L i=[a]
  right : ∀ j ∈ J, contacts t.G t.Z j=[]
  both : ∀ j ∈ J, contacts t.G t.L j ⊆ t.P ∧ (contacts t.G t.L j).length=2
  mates : ∀ H ∈ R, ∀ i ∈ good t.G t.Y t.Z H, contacts t.G t.Z i = F H
  perm : (z::(R.map F).flatten).Perm t.Z

namespace Assigned
variable (a : Assigned s M R I J B)

def group (H : Labels) := minus (good t.G t.Y t.Z H ++ a.F H) s.drop
def A := R.map a.group
def head := if a.z ∈ s.drop then I else a.z::I
noncomputable def interior (_a : Assigned s M R I J B) :=
  minus J (s.drop ++ Near.frontier t.G J I)
noncomputable def choices (_a : Assigned s M R I J B) :=
  minus I (Near.frontier t.G I J)
def f (_a : Assigned s M R I J B) := Stability.incidences t.G I J

include a
theorem clean : I.Nodup ∧ J.Nodup ∧ Avoid I J :=
  nodup_split (a.plan.part.symm.nodup a.plan.certified.hinge.clean.1)

theorem leftsub : I ⊆ M := (List.subset_append_left _ _).trans a.plan.part.subset
theorem rightsub : J ⊆ M := (List.subset_append_right _ _).trans a.plan.part.subset

theorem zfresh : a.z ∉ M :=
  fun m => t.terminal.2.2 _ (mem_meet.mp a.mem).1 (group_mem a.plan.certified.hinge.mem m)

theorem leaf_clean : a.z ∉ (R.map a.F).flatten ∧ (R.map a.F).flatten.Nodup :=
  List.nodup_cons.mp (a.perm.symm.nodup (meet_nd t.terminal.1 t.Y))

theorem leaf_in {H : Labels} (h : H ∈ R) : a.F H ⊆ t.Z :=
  fun _ m => a.perm.subset (.tail _ (group_mem (List.mem_map_of_mem h) m))

theorem leaf_size {H : Labels} (h : H ∈ R) : (a.F H).length = mark t.G t.Y t.Z H := by
  obtain ⟨i,mi⟩ := a.plan.certified.has_good h
  rw [← a.mates _ h _ mi]
  exact (mem_good.mp mi).2

theorem allowance : a.f + t.ε R + t.γ + (s.r-t.b) ≤ B := by
  have := a.plan.bound
  unfold f
  omega

theorem head_mem {x : Nat} : x ∈ a.head ↔ x ∈ I ∨ (x=a.z ∧ a.z ∉ s.drop) := by
  by_cases gone : a.z ∈ s.drop <;> simp [head,gone,or_comm]

theorem group_mem_iff {H : Labels} {x : Nat} :
    x ∈ a.group H ↔ (x ∈ good t.G t.Y t.Z H ∨ x ∈ a.F H) ∧ x ∉ s.drop := by
  rw [group,mem_minus,List.mem_append]

end Assigned
end HHW.ExactPairs.Rainbow.Terminal
