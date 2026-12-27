import Budget.RainbowHinge
import Budget.RainbowChargeBranch

/-!
# Common-contact charges in the terminal frame

For ordinary use, only private marked vertices may remain. When
restoring vertices, a marked vertex adjacent to the removed label
is also allowed: it cannot occur together with that label.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph (Independent neighbours)

variable {n g d q ρ β a : Nat} {t : Frame n g}
    {H V W : Labels} {A C : Groups}

namespace Input

variable (I : Input t d q ρ)
include I

theorem clean_rigid (sub : C.flatten ⊆ t.Y)
    (clean : ∀ y ∈ C.flatten, y ∈ I.T → (contacts t.G t.L y).length=1) :
    Rigid t.G (contacts t.G t.L) t.x t.L C := by
  intro X nd inc ind big
  have host := join_range t.inL (sub.trans t.early_out)
  have size := t.firstLabels
  have hx := (t.forced X nd (inc.trans host) ind (by omega)).2.1
  refine ⟨hx,?_⟩
  intro free
  apply I.isolated.unique _ nd (inc.trans host) ind (by omega)
  intro y m marked
  have my := (List.mem_append.mp (inc m)).resolve_left
    (fun yl => t.initial.2.2 _ yl (I.isolated.marks marked))
  exact free y m (List.mem_filter.mpr ⟨my,decide_eq_true (clean _ my marked)⟩)

theorem fits_budget (s : Scene t.G (contacts t.G t.L) t.L C) (sub : C.flatten ⊆ t.Y)
    (cap : I.r ≤ count (contacts t.G t.L) C + β) :
    Budget (Fits (contacts t.G t.L) t.L C) (count (contacts t.G t.L) C + β) := by
  intro F live valid
  have host := join_range t.inL (sub.trans t.early_out)
  have full (X : Labels) (m : F X) : IndependentSets t.G n t.L.length X := by
    have f := valid _ m
    exact ⟨f.1,f.2.1.trans host,s.fits f,f.2.2.1⟩
  obtain ⟨K,X,m,free,iso,small⟩ := I.budget F live full
  exact ⟨K,X,m,free,iso,Nat.le_trans small cap⟩

/-- The restored vertices need only avoid the available choices V.
If a restored vertex is marked and nonprivate, it must see a. -/
theorem charge_restored (s : Scene t.G (contacts t.G t.L) t.L A)
    (colors : A.length+1=g) (sub : A.flatten ⊆ t.Y)
    (clean : ∀ y ∈ A.flatten, y ∈ I.T →
      (contacts t.G t.L y).length=1 ∨ a ∈ contacts t.G t.L y)
    (nv : V.Nodup) (ne : V ≠ []) (vy : V ⊆ t.Y) (dis : Avoid V A.flatten)
    (same : ∀ v ∈ V, contacts t.G t.L v=[a])
    (apart : ∀ v ∈ V, ∀ y ∈ A.flatten, y ∉ neighbours v t.G)
    (nw : W.Nodup) (sw : W ⊆ A.flatten) (links : ∀ y ∈ W, a ∈ contacts t.G t.L y) :
    V.length-1 + count (contacts t.G t.L) A + W.length ≤ I.r := by
  have host := join_range t.inL (join_range (vy.trans t.early_out) (sub.trans t.early_out))
  have size := t.firstLabels
  obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ ne
  have label := (mem_contacts.mp (show a ∈ contacts t.G t.L v by simp [same _ m])).2
  have avoid := (t.initial.2.2.subset (List.Subset.refl _) vy).join dis.symm
  have c : Removal t.G (contacts t.G t.L) t.x a t.L V A := by
    refine ⟨s,t.critical.1,label,ne,avoid.symm,?_,apart,?_,?_⟩
    · intro i iv y yl adj
      have hit := mem_contacts.mpr ⟨adj,yl⟩
      rw [same _ iv] at hit
      exact List.mem_singleton.mp hit
    · intro X nd inc ind big
      exact (t.forced _ nd (inc.trans host) ind (by omega)).2.1
    intro X nd inc ind big hit free
    apply I.isolated.unique _ nd (inc.trans (join_range t.inL (sub.trans t.early_out))) ind
      (by omega)
    intro y mm marked
    have my := (List.mem_append.mp (inc mm)).resolve_left
      (fun yl => t.initial.2.2 _ yl (I.isolated.marks marked))
    rcases clean y my marked with one | edge
    · exact free y mm (List.mem_filter.mpr ⟨my,decide_eq_true one⟩)
    exact ind _ mm _ hit (mem_contacts.mp edge).1
  exact c.charge (by omega) nv nw sw links host I.budget

/-- In a scene with no restored vertices, remove the specified color H.
Any chosen list W of neighbors in the other colors can be charged. -/
theorem charge_subset (s : Scene t.G (contacts t.G t.L) t.L C)
    (colors : C.length=g) (sub : C.flatten ⊆ t.Y)
    (clean : ∀ y ∈ C.flatten, y ∈ I.T → (contacts t.G t.L y).length=1)
    (cap : I.r ≤ count (contacts t.G t.L) C + β) (mem : H ∈ C)
    (nv : V.Nodup) (ne : V ≠ []) (vh : V ⊆ H)
    (same : ∀ v ∈ V, contacts t.G t.L v=[a])
    (nw : W.Nodup) (sw : W ⊆ (C.erase H).flatten) (links : ∀ y ∈ W, a ∈ contacts t.G t.L y) :
    V.length + W.length ≤ (priv (contacts t.G t.L) H).length + β + 1 := by
  have p := List.perm_cons_erase mem
  have rest := subset_flat (show C.erase H ⊆ C from List.erase_subset)
  have flat := p.flatten.nodup (nodup_split s.data.clean).2.1
  rw [List.flatten_cons] at flat
  obtain ⟨_,na,dis⟩ := nodup_split flat
  have reduce : Scene t.G (contacts t.G t.L) t.L (C.erase H) := by
    have nl := (nodup_split s.data.clean).1
    have sep := (nodup_split s.data.clean).2.2.subset (List.Subset.refl _) rest
    exact ⟨⟨sep.nd nl na,fun _ m => s.data.many _ (List.erase_subset m),
      fun _ m => s.data.shape _ (rest m)⟩,s.loopless,s.labels,
      fun _ m => s.localN _ (rest m),fun _ m => s.incident _ (rest m),
      fun _ h _ k => s.apart _ (List.erase_subset h) _ (List.erase_subset k)⟩
  have sz := p.length_eq
  rw [List.length_cons] at sz
  have vy : V ⊆ t.Y := fun _ v => sub (group_mem mem (vh v))
  have apart (v : Nat) (mv : v ∈ V) (y : Nat) (my : y ∈ (C.erase H).flatten) :
      y ∉ neighbours v t.G := by
    obtain ⟨D,d,k⟩ := List.mem_flatten.mp my
    obtain ⟨diff,dc⟩ := s.data.nodup.mem_erase_iff.mp d
    exact s.apart H mem D dc (Ne.symm diff) v (vh mv) y k
  have le := I.charge_restored reduce (by omega) (rest.trans sub)
    (fun _ m h => .inl (clean _ (rest m) h)) nv ne vy
    (dis.subset vh (List.Subset.refl _)) same apart nw sw links
  rw [count_perm _ p,count_cons] at cap
  omega

end Input

#print axioms Input.charge_subset
#print axioms Input.charge_restored

end HHW.ExactPairs.Rainbow.Terminal
