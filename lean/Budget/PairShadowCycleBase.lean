import Budget.PairShadowGeneral

/-!
# Disjoint five-cycles with at least one defective edge per cycle

Each cycle carries the promise that some two adjacent items are both
defective. The promise is equivalent to five known positive triples.
The family of unions of one edge per cycle attains the full isolation
cost of two labels per block.
-/

namespace HHW.Budget.Shadow.Cycles

open Lower (Touch Valid avoid)

structure Cycle where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat

def Cycle.items (C : Cycle) := [C.a,C.b,C.c,C.d,C.e]

/-- Containing an edge of C. -/
def Cycle.Hit (C : Cycle) (X : List Nat) : Prop :=
  (C.a ∈ X ∧ C.b ∈ X) ∨ (C.b ∈ X ∧ C.c ∈ X) ∨
  (C.c ∈ X ∧ C.d ∈ X) ∨ (C.d ∈ X ∧ C.e ∈ X) ∨ (C.e ∈ X ∧ C.a ∈ X)

/-- The five complements of independent pairs, within the cycle. -/
def Cycle.triples (C : Cycle) :=
  [[C.b,C.d,C.e],[C.c,C.e,C.a],[C.d,C.a,C.b],[C.e,C.b,C.c],[C.a,C.c,C.d]]

def labels : List Cycle → List Nat
  | [] => []
  | C :: cs => C.items ++ labels cs

structure Fits (U : List Nat) (cs : List Cycle) : Prop where
  nd : U.Nodup
  apart : (labels cs).Nodup
  sub : labels cs ⊆ U

def Candidate (U : List Nat) (d : Nat) (cs : List Cycle) (X : List Nat) :=
  Valid U d [] X ∧ ∀ C ∈ cs, C.Hit X

def Can (b h : Nat) (U : List Nat) (d : Nat) (cs : List Cycle) :=
  Tree b h (Candidate U d cs)

variable {C : Cycle} {cs : List Cycle} {U V X Y A B K : List Nat}
  {n d h k b i x : Nat}

theorem Cycle.hit_iff : C.Hit X ↔ ∀ p ∈ C.triples, Touch p X := by
  simp only [Cycle.Hit,Cycle.triples,List.forall_mem_cons,Lower.Pair.cons_touch]
  have nil : ¬ Touch [] X := by simp [Touch]
  simp only [nil,or_false]
  grind

theorem Cycle.Hit.mono (hit : C.Hit X) (sub : ∀ i ∈ C.items, i ∈ X → i ∈ Y) :
    C.Hit Y := by
  have ha := sub C.a (by simp [items])
  have hb := sub C.b (by simp [items])
  have hc := sub C.c (by simp [items])
  have hd := sub C.d (by simp [items])
  have he := sub C.e (by simp [items])
  unfold Hit at *
  grind

theorem labels_len (cs : List Cycle) : (labels cs).length = 5*cs.length := by
  induction cs with
  | nil => rfl
  | cons C cs ih =>
    rw [labels,List.length_append,ih,List.length_cons]
    have : C.items.length = 5 := rfl
    omega

theorem items_sub (m : C ∈ cs) : C.items ⊆ labels cs := by
  induction cs with
  | nil => contradiction
  | cons D cs ih =>
    rw [labels]
    rcases List.mem_cons.mp m with rfl | old
    · exact fun _ im => List.mem_append.mpr (.inl im)
    · exact fun _ im => List.mem_append.mpr (.inr (ih old im))

theorem Fits.head (f : Fits U (C::cs)) : C.items.Nodup :=
  (List.nodup_append.mp f.apart).1

theorem Fits.tail (f : Fits U (C::cs)) : Fits U cs :=
  ⟨f.nd,(List.nodup_append.mp f.apart).2.1,fun _ m => f.sub (List.mem_append.mpr (.inr m))⟩

theorem Fits.disjoint (f : Fits U (C::cs)) (m : i ∈ C.items) : i ∉ labels cs :=
  fun bad => (List.nodup_append.mp f.apart).2.2 i m i bad rfl

theorem Fits.length (f : Fits U cs) : 5*cs.length ≤ U.length :=
  (labels_len _).symm ▸ f.apart.length_le_of_subset f.sub

private def Edge (C : Cycle) (X : List Nat) :=
  X = [C.a,C.b] ∨ X = [C.b,C.c] ∨ X = [C.c,C.d] ∨ X = [C.d,C.e] ∨ X = [C.e,C.a]

private def Bases : List Cycle → List Nat → Prop
  | [], X => X = []
  | C::cs, X => ∃ A B, Edge C A ∧ Bases cs B ∧ X = A ++ B

private theorem Edge.props (nd : C.items.Nodup) (edge : Edge C A) :
    A.Nodup ∧ A ⊆ C.items ∧ A.length = 2 ∧ C.Hit A := by
  simp [Cycle.items] at nd
  rcases edge with rfl|rfl|rfl|rfl|rfl <;> simp [Cycle.items,Cycle.Hit] <;> grind

private theorem Edge.exchange (nd : C.items.Nodup) (edge : Edge C A) (m : x ∈ A) :
    ∃ B, Edge C B ∧ x ∉ B ∧ ∀ i ∈ A, i ≠ x → i ∈ B := by
  simp [Cycle.items] at nd
  rcases edge with rfl|rfl|rfl|rfl|rfl <;> simp at m
  · rcases m with rfl|rfl
    · exact ⟨[C.b,C.c],by simp [Edge],by simp; grind,by simp⟩
    · exact ⟨[C.e,C.a],by simp [Edge],by simp; grind,by simp⟩
  · rcases m with rfl|rfl
    · exact ⟨[C.c,C.d],by simp [Edge],by simp; grind,by simp⟩
    · exact ⟨[C.a,C.b],by simp [Edge],by simp; grind,by simp⟩
  · rcases m with rfl|rfl
    · exact ⟨[C.d,C.e],by simp [Edge],by simp; grind,by simp⟩
    · exact ⟨[C.b,C.c],by simp [Edge],by simp; grind,by simp⟩
  · rcases m with rfl|rfl
    · exact ⟨[C.e,C.a],by simp [Edge],by simp; grind,by simp⟩
    · exact ⟨[C.c,C.d],by simp [Edge],by simp; grind,by simp⟩
  · rcases m with rfl|rfl
    · exact ⟨[C.a,C.b],by simp [Edge],by simp; grind,by simp⟩
    · exact ⟨[C.d,C.e],by simp [Edge],by simp; grind,by simp⟩

private theorem Bases.live (cs : List Cycle) : ∃ X, Bases cs X := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons C cs ih =>
    obtain ⟨X,f⟩ := ih
    exact ⟨[C.a,C.b]++X,_,_,Or.inl rfl,f,rfl⟩

private theorem Bases.props (f : Fits U cs) (base : Bases cs X) :
    X.Nodup ∧ X ⊆ labels cs ∧ X.length = 2*cs.length ∧ ∀ C ∈ cs, C.Hit X := by
  induction cs generalizing X with
  | nil =>
    have eq : X = [] := base
    simp [eq]
  | cons C cs ih =>
    obtain ⟨A,B,edge,tail,rfl⟩ := base
    obtain ⟨na,sa,la,hit⟩ := edge.props f.head
    obtain ⟨nb,sb,lb,ok⟩ := ih f.tail tail
    refine ⟨List.nodup_append.mpr ⟨na,nb,?_⟩,?_,?_,?_⟩
    · intro i mi j mj eq
      subst j
      exact f.disjoint (sa mi) (sb mj)
    · intro i mi
      exact List.mem_append.mpr ((List.mem_append.mp mi).imp (fun m => sa m) (fun m => sb m))
    · rw [List.length_append,la,lb,List.length_cons]
      omega
    · intro D m
      rcases List.mem_cons.mp m with rfl | old
      · exact hit.mono (fun _ _ im => List.mem_append.mpr (.inl im))
      · exact (ok _ old).mono (fun _ _ im => List.mem_append.mpr (.inr im))

private theorem Bases.exchange (f : Fits U cs) (base : Bases cs X) (m : x ∈ X) :
    ∃ Y, Bases cs Y ∧ x ∉ Y ∧ ∀ i ∈ X, i ≠ x → i ∈ Y := by
  induction cs generalizing X with
  | nil =>
    have eq : X = [] := base
    simp [eq] at m
  | cons C cs ih =>
    obtain ⟨A,B,edge,tail,rfl⟩ := base
    have sa := (edge.props f.head).2.1
    have sb := (tail.props f.tail).2.1
    rcases List.mem_append.mp m with ma | mb
    · obtain ⟨A',newA,miss,sub⟩ := edge.exchange f.head ma
      refine ⟨A'++B,⟨_,_,newA,tail,rfl⟩,?_,?_⟩
      · intro bad
        exact (List.mem_append.mp bad).elim miss (fun b => f.disjoint (sa ma) (sb b))
      intro i mi ne
      exact List.mem_append.mpr ((List.mem_append.mp mi).imp_left (fun t => sub _ t ne))
    · obtain ⟨B',newB,miss,sub⟩ := ih f.tail tail mb
      refine ⟨A++B',⟨_,_,edge,newB,rfl⟩,?_,?_⟩
      · intro bad
        exact (List.mem_append.mp bad).elim (fun a => f.disjoint (sa a) (sb mb)) miss
      intro i mi ne
      exact List.mem_append.mpr ((List.mem_append.mp mi).imp_right (fun t => sub _ t ne))

private theorem Bases.full (f : Fits U cs) : IsolationBound (Bases cs) (2*cs.length) := by
  intro K X base ksub isolate
  obtain ⟨nx,_,len,_⟩ := base.props f
  rw [← len]
  apply nx.length_le_of_subset
  intro x m
  apply Classical.byContradiction
  intro miss
  obtain ⟨Y,by',bad,sub⟩ := base.exchange f m
  apply bad
  apply isolate Y by' _ m
  intro i ik
  have ix : i ≠ x := by rintro rfl; exact miss ik
  exact sub _ (ksub ik) ix

private theorem has_base (hit : ∀ C ∈ cs, C.Hit X) : ∃ A, Bases cs A ∧ A ⊆ X := by
  induction cs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons C cs ih =>
    obtain ⟨B,base,sub⟩ := ih (fun D m => hit D (.tail _ m))
    have : ∃ K, Edge C K ∧ K ⊆ X := by
      rcases hit C (.head _) with e|e|e|e|e
      · exact ⟨[C.a,C.b],by simp [Edge],by simp [e.1,e.2]⟩
      · exact ⟨[C.b,C.c],by simp [Edge],by simp [e.1,e.2]⟩
      · exact ⟨[C.c,C.d],by simp [Edge],by simp [e.1,e.2]⟩
      · exact ⟨[C.d,C.e],by simp [Edge],by simp [e.1,e.2]⟩
      · exact ⟨[C.e,C.a],by simp [Edge],by simp [e.1,e.2]⟩
    obtain ⟨K,edge,sk⟩ := this
    exact ⟨K++B,⟨_,_,edge,base,rfl⟩,fun _ m =>
      (List.mem_append.mp m).elim (fun h => sk h) (fun h => sub h)⟩

theorem Candidate.size (f : Fits U cs) (p : Candidate U d cs X) :
    2*cs.length ≤ d ∧ d ≤ U.length := by
  obtain ⟨A,base,sub⟩ := has_base p.2
  have a := base.props f
  rw [← p.1.2.2.1,← a.2.2.1]
  exact ⟨a.1.length_le_of_subset sub,p.1.1.length_le_of_subset p.1.2.1⟩

/-- Two positive labels per cycle, in addition to the full cost
    of the remaining unrestricted population with the original budget. -/
theorem lower (f : Fits U cs) (lo : 2*cs.length ≤ d) (lt : d < U.length)
    (sol : Can b h U d cs) :
    2*cs.length ≤ h ∧ Solvable b (U.length-2*cs.length) (d-2*cs.length) (h-2*cs.length) := by
  have well : Uniform U (2*cs.length) [] (Bases cs) := by
    intro A base
    obtain ⟨nd,sub,size,_⟩ := base.props f
    exact ⟨nd,sub.trans f.sub,size,by simp⟩
  refine additive sol f.nd well (Bases.live _) (by omega) ?_ (Bases.full f)
  intro A Y base val
  obtain ⟨nd,sub,size,hits⟩ := base.props f
  have fresh (i) (mi : i ∈ Y) : i ∈ U ∧ i ∉ A := by
    simpa [avoid] using val.2.1 mi
  refine ⟨⟨List.nodup_append.mpr ⟨nd,val.1,?_⟩,?_,?_,by simp⟩,?_⟩
  · intro i ia j jy e
    subst j
    exact (fresh _ jy).2 ia
  · intro i m
    exact (List.mem_append.mp m).elim (fun ma => f.sub (sub ma)) (fun my => (fresh _ my).1)
  · rw [List.length_append,size,val.2.2.1]
    omega
  · exact fun C m => (hits C m).mono (fun _ _ hx => List.mem_append.mpr (.inl hx))

#print axioms Cycle.hit_iff
#print axioms lower

end HHW.Budget.Shadow.Cycles
