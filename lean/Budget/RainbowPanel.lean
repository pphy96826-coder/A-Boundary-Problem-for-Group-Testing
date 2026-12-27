import Budget.RainbowFrame

/-! # Representatives of the terminal cliques in an earlier independent set -/

namespace HHW.ExactPairs.Rainbow.Terminal
open Graph (Independent neighbours)

variable {n g : Nat} {H W : Labels} {U : Groups} {t : Frame n g}

namespace Frame
variable (t : Frame n g)

theorem terminal_tree : ∃ a ∈ t.A, Hierarchy (Edges a (contacts t.K t.A)) t.A t.B := by
  have pos := t.lastColors
  have sz := t.lastLabels
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil t.A (List.length_pos_iff.mp (by omega))
  have rigid : Rigid t.K (contacts t.K t.A) a t.A t.B := by
    intro W nd sub ind large
    have only := t.unique _ nd (sub.trans t.last.subset) ind (by omega)
    have full : t.A ⊆ W := by
      intro z mz
      apply Classical.byContradiction
      intro no
      have diff := (List.nodup_cons.mpr ⟨no,nd⟩).length_le_of_subset
        (List.cons_subset.mpr ⟨mz,only⟩)
      rw [List.length_cons] at diff
      omega
    exact ⟨full ma,fun _ => only⟩
  have sys := t.late.system ma (by omega) rigid
  exact ⟨a,ma,sys.hierarchy⟩

end Frame

namespace Panel

variable (w : Panel t)

theorem fill (m : H ∈ t.B) : 1 ≤ (meet H w.W).length := by
  apply Nat.le_of_not_gt
  intro none
  have no (v : Nat) (mv : v ∈ H) : v ∉ w.W := by
    intro mem
    have pos := List.length_pos_of_mem (mem_meet.mpr ⟨mv,mem⟩)
    omega
  have size := t.late.data.many H m
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil H (List.length_pos_iff.mp (by omega))
  have ind : Independent t.G (u::w.W) := by
    apply Graph.Independent.cons t.loopless w.stable
    intro v mv e
    exact no _ (t.same_clique m mu (w.later mv) (t.old _ _ e)) mv
  have sub := List.cons_subset.mpr ⟨t.late_out (group_mem m mu),w.earlier.trans t.early_out⟩
  obtain ⟨_,hx,hy⟩ := t.forced _ (List.nodup_cons.mpr ⟨no _ mu,w.clean⟩) sub ind
    (by simp [w.width])
  have eq (x : Nat) (l : x ∈ t.L) (a : x ∈ u::w.W) : x=u :=
    (List.mem_cons.mp a).resolve_right (fun b => t.initial.2.2 _ l (w.earlier b))
  exact t.sep ((eq _ t.critical.1 hx).trans (eq _ t.critical.2 hy).symm)

theorem load (sub : U ⊆ t.B) : U.length ≤ (meet U.flatten w.W).length := by
  induction U with
  | nil => simp
  | cons H U ih =>
    obtain ⟨m,q⟩ := List.cons_subset.mp sub
    have first := w.fill m
    have tail := ih q
    rw [List.length_cons,List.flatten_cons,meet_append,List.length_append]
    omega

theorem merged : ∃ H ∈ t.B, 2 ≤ (meet H w.W).length := by
  apply Classical.byContradiction
  intro bad
  have le (U : Groups) (sub : U ⊆ t.B) :
      (meet U.flatten w.W).length ≤ U.length := by
    induction U with
    | nil => simp [meet]
    | cons H U ih =>
      obtain ⟨m,q⟩ := List.cons_subset.mp sub
      have first : (meet H w.W).length < 2 := Nat.lt_of_not_ge (fun p => bad ⟨_,m,p⟩)
      have tail := ih q
      rw [List.length_cons,List.flatten_cons,meet_append,List.length_append]
      omega
  have h := le t.B (List.Subset.refl _)
  rw [meet_size t.terminal.2.1 w.clean w.later,w.width] at h
  have full := t.lastColors
  omega

end Panel

end HHW.ExactPairs.Rainbow.Terminal
