import Budget.PairShadowCycleBase

/-!
# Resolving a single five-cycle

Process an adjacent pair and if necessary one or two more labels.
Each outcome removes a fixed number of good and defective labels.
A known good label may be retained in the smaller problem.
-/

namespace HHW.Budget.Shadow.Cycles

open Lower (Touch Valid avoid)

variable {C : Cycle} {cs : List Cycle} {U V X Y K L : List Nat}
  {n d e h b i x p : Nat} {P Q : List Nat → Prop}

/-- Charge p tests only on histories with a feasible input. -/
private def Room (b h p : Nat) (P : List Nat → Prop) : Prop :=
  ∀ X, P X → p ≤ h ∧ Tree b (h-p) P

private theorem Room.tree (r : Room b h p P) : Tree b (h-p) P := by
  by_cases live : ∃ X, P X
  · obtain ⟨X,hx⟩ := live
    exact (r _ hx).2
  · exact .leaf (fun X _ hx _ => False.elim (live ⟨X,hx⟩))

private theorem ask (x : Nat)
    (no : Room b h (p+1) (fun Y => P Y ∧ x ∉ Y))
    (yes : Room b h (p+1) (fun Y => P Y ∧ x ∈ Y)) :
    Room b h p P := by
  intro X hx
  have len : p+1 ≤ h := by
    by_cases m : x ∈ X
    · exact (yes X ⟨hx,m⟩).1
    · exact (no X ⟨hx,m⟩).1
  refine ⟨by omega,?_⟩
  rw [show h-p=h-(p+1)+1 by omega]
  apply Equal.ask_small [x] (by simp)
  · exact no.tree.mono (fun _ hy => ⟨hy.1,fun m => hy.2 ⟨x,m,.head _⟩⟩)
  · apply yes.tree.mono
    rintro Y ⟨hy,i,iy,iq⟩
    exact ⟨hy,List.mem_singleton.mp iq ▸ iy⟩

/-- The three possible triples (known defectives, known good, tests). -/
def Outcome (u v p : Nat) :=
  (u=2 ∧ v=0 ∧ p=2) ∨ (u=2 ∧ v=2 ∧ p=3) ∨ (u=3 ∧ v=1 ∧ p=4)

private theorem inspect (nd : C.items.Nodup) (hit : ∀ X, P X → C.Hit X)
    (cont : ∀ {Q : List Nat → Prop} {p : Nat} (K L : List Nat),
      Outcome K.length L.length p → (K++L).Nodup → K++L ⊆ C.items →
      (∀ X, Q X → P X ∧ K ⊆ X ∧ ¬ Touch L X) → Room b h p Q) :
    Room b h 0 P := by
  simp [Cycle.items] at nd
  unfold Cycle.Hit at hit
  apply ask C.a
  · apply ask C.b
    · apply ask C.c
      · apply cont [C.d,C.e] [C.a,C.b] (by simp [Outcome]) (by simp; grind)
          (by simp [Cycle.items])
        intro X hx
        have := hit X hx.1.1.1
        simp [Touch]
        grind
      · apply cont [C.c,C.d] [C.a,C.b] (by simp [Outcome]) (by simp; grind)
          (by simp [Cycle.items])
        intro X hx
        have := hit X hx.1.1.1
        simp [Touch]
        grind
    · apply ask C.d
      · apply cont [C.b,C.c] [C.a,C.d] (by simp [Outcome]) (by simp; grind)
          (by simp [Cycle.items])
        intro X hx
        have := hit X hx.1.1.1
        simp [Touch]
        grind
      · apply ask C.c
        · apply cont [C.b,C.d,C.e] [C.a] (by simp [Outcome]) (by simp; grind)
            (by simp [Cycle.items])
          intro X hx
          have := hit X hx.1.1.1.1
          simp [Touch]
          grind
        · apply cont [C.b,C.d,C.c] [C.a] (by simp [Outcome]) (by simp; grind)
            (by simp [Cycle.items])
          intro X hx
          simp [Touch]
          grind
  · apply ask C.b
    · apply ask C.d
      · apply cont [C.a,C.e] [C.b,C.d] (by simp [Outcome]) (by simp; grind)
          (by simp [Cycle.items])
        intro X hx
        have := hit X hx.1.1.1
        simp [Touch]
        grind
      · apply ask C.e
        · apply cont [C.a,C.d,C.c] [C.b] (by simp [Outcome]) (by simp; grind)
            (by simp [Cycle.items])
          intro X hx
          have := hit X hx.1.1.1.1
          simp [Touch]
          grind
        · apply cont [C.a,C.d,C.e] [C.b] (by simp [Outcome]) (by simp; grind)
            (by simp [Cycle.items])
          intro X hx
          simp [Touch]
          grind
    · apply cont [C.a,C.b] [] (by simp [Outcome]) (by simp; grind)
        (by simp [Cycle.items])
      intro X hx
      simp [Touch]
      grind

/-- Erasing known defectives outside the remaining cycles preserves
    every remaining promise. -/
private theorem remove_bad (f : Fits U cs) (nd : K.Nodup) (sub : K ⊆ U)
    (apart : ∀ i ∈ K, i ∉ labels cs)
    (known : ∀ X, P X → Candidate U d cs X ∧ K ⊆ X)
    (cont : ∀ V e, Fits V cs → V.length + K.length = U.length →
      e + K.length = d → 2*cs.length ≤ e → e ≤ V.length →
      p ≤ h ∧ Can b (h-p) V e cs) : Room b h p P := by
  induction K generalizing P U d with
  | nil =>
    intro X hx
    obtain ⟨lo,hi⟩ := Candidate.size f (known _ hx).1
    obtain ⟨le,t⟩ := cont U d f rfl rfl lo hi
    exact ⟨le,Tree.mono t (fun _ m => (known _ m).1)⟩
  | cons a K ih =>
    intro X hx
    have ua := (List.cons_subset.mp sub).1
    have away := apart _ (.head _)
    have f' : Fits (U.erase a) cs := by
      refine ⟨f.nd.erase _,f.apart,?_⟩
      intro i m
      exact f.nd.mem_erase_iff.mpr ⟨by rintro rfl; exact away m,f.sub m⟩
    have ka := (List.nodup_cons.mp nd).1
    have sub' : K ⊆ U.erase a := by
      intro i m
      exact f.nd.mem_erase_iff.mpr ⟨by rintro rfl; exact ka m,sub (.tail _ m)⟩
    let Q (Y : List Nat) := ∃ Z, P Z ∧ Y = Z.erase a
    have known' : ∀ Y, Q Y → Candidate (U.erase a) (d-1) cs Y ∧ K ⊆ Y := by
      rintro _ ⟨Z,hz,rfl⟩
      obtain ⟨⟨val,hits⟩,all⟩ := known _ hz
      have az := all (.head _)
      refine ⟨⟨⟨val.1.erase _,?_,by rw [List.length_erase_of_mem az,val.2.2.1],
        by simp⟩,?_⟩,?_⟩
      · intro i m
        obtain ⟨ne,iz⟩ := val.1.mem_erase_iff.mp m
        exact f.nd.mem_erase_iff.mpr ⟨ne,val.2.1 iz⟩
      · intro D m
        apply (hits D m).mono
        intro i mem iz
        have ne : i ≠ a := by rintro rfl; exact away (items_sub m mem)
        exact val.1.mem_erase_iff.mpr ⟨ne,iz⟩
      · intro i m
        exact val.1.mem_erase_iff.mpr ⟨by rintro rfl; exact ka m,all (.tail _ m)⟩
    have ax := (known _ hx).2 (.head _)
    have pos := List.length_pos_of_mem ax
    rw [(known _ hx).1.1.2.2.1] at pos
    have pay : Room b h p Q := by
      refine ih f' (List.nodup_cons.mp nd).2 sub' (fun i m => apart i (.tail _ m)) known' ?_
      intro V e fv lu ed el eu
      have := List.length_pos_of_mem ua
      rw [List.length_erase_of_mem ua] at lu
      exact cont V e fv (by rw [List.length_cons]; omega) (by rw [List.length_cons]; omega) el eu
    refine ⟨(pay _ ⟨X,hx,rfl⟩).1,restore (a := a) pay.tree ?_⟩
    exact fun Z hz => ⟨(known _ hz).1.1.1,(known _ hz).2 (.head _),Z,hz,rfl⟩

/-- To solve a sequence of disjoint cycles it suffices to cover the
    three possible outcomes for the first one. No large test is used. -/
theorem scan (f : Fits U (C::cs))
    (cont : ∀ V e u v p, Fits V cs → Outcome u v p → V.length+u+v = U.length →
      e+u=d → 2*cs.length ≤ e → e ≤ V.length → p ≤ h ∧ Can b (h-p) V e cs) :
    Can b h U d (C::cs) := by
  refine Room.tree (p := 0) ?_
  apply inspect (C := C) f.head (fun _ m => m.2 _ (.head _))
  intro Q p K L shape nd sub known
  obtain ⟨nk,nl,separate⟩ := List.nodup_append.mp nd
  have kl : K ⊆ C.items := fun _ m => sub (List.mem_append.mpr (.inl m))
  have ll : L ⊆ C.items := fun _ m => sub (List.mem_append.mpr (.inr m))
  have cu : C.items ⊆ U := fun _ m => f.sub (List.mem_append.mpr (.inl m))
  have f' : Fits (avoid U L) cs := by
    refine ⟨f.nd.sublist (List.filter_sublist ..),f.tail.apart,?_⟩
    intro i m
    exact List.mem_filter.mpr ⟨f.tail.sub m,decide_eq_true (fun il => f.disjoint (ll il) m)⟩
  have sub' : K ⊆ avoid U L := by
    intro i m
    exact List.mem_filter.mpr ⟨cu (kl m),decide_eq_true (fun il => separate i m i il rfl)⟩
  apply remove_bad (d := d) f' nk sub' (fun _ m => f.disjoint (kl m))
  · intro X mx
    obtain ⟨⟨val,hits⟩,kX,good⟩ := known _ mx
    exact ⟨⟨Equal.noValid val good,fun _ m => hits _ (.tail _ m)⟩,kX⟩
  · intro V e fv size ed lo hi
    have := Equal.avoid_len f.nd nl (ll.trans cu)
    exact cont V e K.length L.length p fv shape (by omega) ed lo hi

#print axioms scan

end HHW.Budget.Shadow.Cycles
