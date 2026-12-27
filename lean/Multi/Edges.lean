import Multi.Physical

/-!
Candidate pairs have a graph description of simultaneous addition.
All neighbors of the allowed labels must form a clique.
-/

namespace HHW.Clique.Multi

variable {x y i j a : Nat} {U X Y : List Nat}
  {B : Nat → Prop} {G : Nat → Nat → Prop}

/-- A simple undirected graph on integer labels. -/
structure Simple (G : Nat → Nat → Prop) : Prop where
  symm : ∀ {x y}, G x y → G y x
  ne : ∀ {x y}, G x y → x ≠ y

/-- Its edges, regarded as all possible defective sets. -/
def Edges (G : Nat → Nat → Prop) (X : List Nat) : Prop :=
  ∃ i j, G i j ∧ X.Perm [i,j]

/-- The union of the neighborhoods of B is a clique. -/
def NeighborsComplete (B : Nat → Prop) (G : Nat → Nat → Prop) : Prop :=
  ∀ x y, B x → B y → ∀ i j, G x i → G y j → i ≠ j → G i j

private theorem edge_mem (e : X.Perm [x,i]) : a ∈ X ↔ a = x ∨ a = i := by
  rw [e.mem_iff]
  simp

private theorem Edges.at_label (g : Simple G) (p : Edges G X) (m : x ∈ X) :
    ∃ i, G x i ∧ X.Perm [x,i] := by
  obtain ⟨i,j,ij,e⟩ := p
  rcases (edge_mem e).mp m with rfl | rfl
  · exact ⟨j,ij,e⟩
  · exact ⟨i,g.symm ij,e.trans (.swap _ _ _)⟩

theorem Edges.uniform (g : Simple G) : Uniform 2 (Edges G) := by
  rintro X ⟨i,j,ij,e⟩
  have nd : [i,j].Nodup := by simp [g.ne ij]
  exact ⟨nd.perm e.symm,e.length_eq⟩

private theorem Third.simplicial (c : Third B (Edges G)) (g : Simple G)
    (bx : B x) (xi : G x i) (xj : G x j) (ne : i ≠ j) : G i j := by
  have px : Edges G [x,i] := ⟨x,i,xi,.refl _⟩
  have py : Edges G [x,j] := ⟨x,j,xj,.refl _⟩
  have neq : ¬ [x,i].Perm [x,j] := by
    intro e
    exact ((edge_mem e).mp (.tail _ (.head _))).elim (g.ne xi).symm ne
  obtain ⟨Z,pz,out,sub,_⟩ := c.exchange (Edges.uniform g) bx _ _ px py (.head _) (.head _) neq
  have allowed (k) (kz : k ∈ Z) : k = i ∨ k = j := by
    have nx : k ≠ x := fun e => out (e ▸ kz)
    have m := sub kz
    simpa [nx] using m
  obtain ⟨u,v,uv,e⟩ := pz
  have um := allowed u (e.mem_iff.mpr (.head _))
  have vm := allowed v (e.mem_iff.mpr (.tail _ (.head _)))
  rcases um with rfl | rfl <;> rcases vm with rfl | rfl
  · exact False.elim (g.ne uv rfl)
  · exact uv
  · exact g.symm uv
  · exact False.elim (g.ne uv rfl)

theorem Third.neighbors (c : Third B (Edges G)) (g : Simple G) : NeighborsComplete B G := by
  intro x y bx by' i j xi yj ne
  by_cases iy : i = y
  · exact iy.symm ▸ yj
  by_cases jx : j = x
  · exact jx.symm ▸ g.symm xi
  have px : Edges G [x,i] := ⟨x,i,xi,.refl _⟩
  have py : Edges G [y,j] := ⟨y,j,yj,.refl _⟩
  have out : j ∉ [x,i] := by simp [jx,ne.symm]
  obtain ⟨Z,pz,zx,zy,sub,side⟩ := c _ _ px py x (.head _) bx y (.head _) by'
    j (.tail _ (.head _)) out jx (g.ne yj).symm
  rcases side with l | r
  · have iz := l (mem_visible.mpr ⟨.tail _ (.head _),(g.ne xi).symm,iy⟩)
    obtain ⟨k,ik,e⟩ := pz.at_label g iz
    have m := sub (e.mem_iff.mpr (.tail _ (.head _)))
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with kx | ki | ky | kj
    · subst k
      exact False.elim (zx (e.trans (.swap _ _ _)))
    · exact False.elim (g.ne ik ki.symm)
    · subst k
      exact c.simplicial g by' (g.symm ik) yj ne
    · exact kj ▸ ik
  · have jz := r (mem_visible.mpr ⟨.tail _ (.head _),jx,(g.ne yj).symm⟩)
    obtain ⟨k,jk,e⟩ := pz.at_label g jz
    have m := sub (e.mem_iff.mpr (.tail _ (.head _)))
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with kx | ki | ky | kj
    · subst k
      exact c.simplicial g bx xi (g.symm jk) ne
    · exact ki ▸ g.symm jk
    · subst k
      exact False.elim (zy (e.trans (.swap _ _ _)))
    · exact False.elim (g.ne jk kj.symm)

theorem NeighborsComplete.third (c : NeighborsComplete B G) (g : Simple G) :
    Third B (Edges G) := by
  intro X Y px py x ix bx y iy by' a ay ax nx ny
  obtain ⟨i,xi,e⟩ := px.at_label g ix
  obtain ⟨j,yj,f⟩ := py.at_label g iy
  have aj := ((edge_mem f).mp ay).resolve_left ny
  subst j
  have ia : i ≠ a := fun h => ax ((edge_mem e).mpr (.inr h.symm))
  have pick : ∃ k ∈ X, G k a ∧ k ≠ y ∧ visible x y X ⊆ [k,a] := by
    by_cases eq : i = y
    · subst i
      refine ⟨x,ix,c y y by' by' x a (g.symm xi) yj nx.symm,g.ne xi,?_⟩
      intro k km
      obtain ⟨kx,ox,oy⟩ := mem_visible.mp km
      exact False.elim (((edge_mem e).mp kx).elim ox oy)
    · refine ⟨i,(edge_mem e).mpr (.inr rfl),c x y bx by' i a xi yj ia,eq,?_⟩
      intro k km
      obtain ⟨kx,ox,_⟩ := mem_visible.mp km
      exact List.mem_cons.mpr (.inl (((edge_mem e).mp kx).resolve_left ox))
  obtain ⟨k,kx,ka,ky,sub⟩ := pick
  refine ⟨[k,a],⟨k,a,ka,.refl _⟩,fun p => ax (p.mem_iff.mp (.tail _ (.head _))),?_,?_,.inl sub⟩
  · intro p
    have m := p.mem_iff.mpr iy
    exact ((edge_mem (List.Perm.refl [k,a])).mp m).elim ky.symm ny.symm
  · intro l lm
    rcases (edge_mem (List.Perm.refl [k,a])).mp lm with rfl | rfl
    · exact List.mem_append.mpr (.inl kx)
    · exact List.mem_append.mpr (.inr ay)

theorem edge_physical_iff (g : Simple G) (nd : U.Nodup)
    (ground : ∀ i j, G i j → i ∈ U) :
    PhysicalOn U B (Edges G) ↔ NeighborsComplete B G := by
  have inputs : ∀ X, Edges G X → X.Nodup ∧ X ⊆ U := by
    intro X p
    refine ⟨(Edges.uniform g X p).1,?_⟩
    intro x xm
    obtain ⟨i,xi,_⟩ := p.at_label g xm
    exact ground _ _ xi
  exact (physical_iff nd inputs).trans
    ⟨fun c => c.neighbors g,fun c => c.third g⟩

/-- Attach one private leaf to every vertex of the graph on [0,n).
    An original vertex u becomes 2u and its leaf becomes 2u+1. -/
def Pendant (n : Nat) (G : Nat → Nat → Prop) (x y : Nat) : Prop :=
  (∃ u < n, (x = 2*u ∧ y = 2*u+1) ∨ (x = 2*u+1 ∧ y = 2*u)) ∨
  (∃ u < n, ∃ v < n, G u v ∧ x = 2*u ∧ y = 2*v)

variable {n u v : Nat}

theorem Simple.pendant (g : Simple G) (n : Nat) : Simple (Pendant n G) := by
  constructor
  · rintro x y (⟨u,un,⟨a,b⟩ | ⟨a,b⟩⟩ | ⟨u,un,v,vn,uv,a,b⟩)
    · exact .inl ⟨u,un,.inr ⟨b,a⟩⟩
    · exact .inl ⟨u,un,.inl ⟨b,a⟩⟩
    · exact .inr ⟨v,vn,u,un,g.symm uv,b,a⟩
  · rintro x y (⟨u,un,⟨a,b⟩ | ⟨a,b⟩⟩ | ⟨u,un,v,vn,uv,a,b⟩)
    · omega
    · omega
    · have := g.ne uv
      omega

private theorem pendant_in_range (m : Pendant n G x y) : x ∈ List.range (2*n) := by
  apply List.mem_range.mpr
  rcases m with ⟨u,un,⟨a,b⟩ | ⟨a,b⟩⟩ | ⟨u,un,v,vn,uv,a,b⟩ <;> omega

private theorem pendant_core (m : Pendant n G (2*u) (2*v)) : G u v := by
  rcases m with ⟨i,im,⟨a,b⟩ | ⟨a,b⟩⟩ | ⟨i,im,j,jm,ij,a,b⟩
  · omega
  · omega
  · have ui : u = i := by omega
    have vj : v = j := by omega
    exact ui.symm ▸ vj.symm ▸ ij

private theorem pendant_leaf (m : Pendant n G (2*u+1) x) : x = 2*u := by
  rcases m with ⟨i,im,⟨a,b⟩ | ⟨a,b⟩⟩ | ⟨i,im,j,jm,ij,a,b⟩ <;> omega

/-- Every simple graph without isolated vertices is realized as the
    compatibility graph of the labels that can be priced individually.
    The allowable sets of price coordinates are exactly its cliques. -/
theorem realize_graph (g : Simple G) (no_isolates : ∀ u < n, ∃ v < n, G u v) :
    PhysicalOn (List.range (2*n)) B (Edges (Pendant n G)) ↔
      (∀ u < n, ¬ B (2*u)) ∧
      ∀ u < n, ∀ v < n, B (2*u+1) → B (2*v+1) → u ≠ v → G u v := by
  rw [edge_physical_iff (g.pendant n) List.nodup_range (fun _ _ => pendant_in_range)]
  constructor
  · intro c
    constructor
    · intro u un bu
      obtain ⟨v,vn,uv⟩ := no_isolates u un
      have m : Pendant n G (2*u+1) (2*v) :=
        c _ _ bu bu _ _ (.inl ⟨u,un,.inl ⟨rfl,rfl⟩⟩)
          (.inr ⟨u,un,v,vn,uv,rfl,rfl⟩) (by omega)
      have := pendant_leaf m
      have := g.ne uv
      omega
    · intro u un v vn bu bv ne
      exact pendant_core (n := n) (c _ _ bu bv _ _
        (.inl ⟨u,un,.inr ⟨rfl,rfl⟩⟩) (.inl ⟨v,vn,.inr ⟨rfl,rfl⟩⟩) (by omega))
  · rintro ⟨out,clique⟩ x y bx by' i j xi yj ne
    have leaf (x i) (b : B x) (e : Pendant n G x i) :
        ∃ u < n, x = 2*u+1 ∧ i = 2*u := by
      rcases e with ⟨u,un,⟨a,_⟩ | ⟨a,h⟩⟩ | ⟨u,un,_,_,_,a,_⟩
      · exact False.elim (out u un (a ▸ b))
      · exact ⟨u,un,a,h⟩
      · exact False.elim (out u un (a ▸ b))
    obtain ⟨u,un,xu,iu⟩ := leaf x i bx xi
    obtain ⟨v,vn,yv,jv⟩ := leaf y j by' yj
    exact .inr ⟨u,un,v,vn,clique u un v vn (xu ▸ bx) (yv ▸ by') (by omega),iu,jv⟩

#print axioms edge_physical_iff
#print axioms realize_graph

end HHW.Clique.Multi
