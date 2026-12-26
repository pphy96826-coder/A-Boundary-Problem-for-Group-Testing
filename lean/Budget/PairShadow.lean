import Budget.PairShadowPath
import Budget.PairTuran

/-!
# A second graph lower bound for exact pairs

While possible, take positive answers leaving some cover of size d-1.
At a query ending this prefix each endpoint is absent from every such
cover. Isolate one cover X by the shadow argument, paying for the
additional defective separately. The positive graph on X has a Turán
bound. For every vertex of X, either there are two incident cross edges
or one such edge and a paid label in the isolating list.
-/

namespace HHW.ExactPairs

open Lower (Touch Valid)
open Graph

namespace Shadow

variable {n d h x z a b : Nat} {E : Edges} {P : List Nat → Prop}
  {K X Y U : List Nat}

/-- A fixed-size cover need only hit each positive edge once. -/
def Family (n d : Nat) (E : Edges) (X : List Nat) : Prop :=
  Valid (List.range n) d [] X ∧ Cover E X

private def outside (n : Nat) (X : List Nat) :=
  (List.range n).filter (fun y => !(decide (y ∈ X)))

private theorem mem_outside : x ∈ outside n X ↔ x < n ∧ x ∉ X := by
  simp [outside]

private theorem size_outside (nd : X.Nodup) (sub : X ⊆ List.range n) :
    (outside n X).length + X.length = n := by
  let f := fun y => decide (y ∈ X)
  have nd' : ((List.range n).filter f).Nodup := List.Pairwise.filter _ List.nodup_range
  have eq : X.length = ((List.range n).filter f).length := by
    apply Nat.le_antisymm
    · exact nd.length_le_of_subset (fun i hi => List.mem_filter.mpr ⟨sub hi,decide_eq_true hi⟩)
    · exact nd'.length_le_of_subset (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
  rw [eq,Nat.add_comm,← List.length_range (n := n)] -- normalize the universe
  simpa [outside,f] using filter_lengths (List.range n) f

private theorem cover_of_independent (dom : Within (List.range n) E)
    (nd : Y.Nodup) (sub : Y ⊆ List.range n) (indep : Independent E Y)
    (len : Y.length+d=n) : Family n d E (outside n Y) := by
  refine ⟨⟨List.Pairwise.filter _ List.nodup_range,(List.filter_sublist ..).subset,
    by have := size_outside nd sub; omega,by simp⟩,?_⟩
  intro u v m
  obtain ⟨ua,va⟩ := dom u v m
  by_cases yes : u ∈ Y
  · refine .inr (mem_outside.mpr ⟨List.mem_range.mp va,?_⟩)
    exact fun vy => indep _ yes _ vy (adjacent.mpr (.inl m))
  exact .inl (mem_outside.mpr ⟨List.mem_range.mp ua,yes⟩)

private theorem inside (dom : Within (List.range n) E)
    (val : Family n d E X) (ha : a < n)
    (uncovered : ∀ Z, Family n d E Z → a ∉ Z)
    (nd : Y.Nodup) (sub : Y ⊆ X) (indep : Independent E Y) :
    Y.length ≤ n-d-1 := by
  apply Nat.le_of_not_gt
  intro large
  let C := Y.take (n-d)
  have cy : C ⊆ Y := List.take_subset ..
  have nc : C.Nodup := nd.sublist (List.take_sublist ..)
  have dn := val.1.1.length_le_of_subset val.1.2.1
  rw [val.1.2.2.1,List.length_range] at dn
  have len : C.length+d=n := by
    unfold C
    rw [List.length_take]
    omega
  have alt := cover_of_independent dom nc ((cy.trans sub).trans val.1.2.1)
    (indep.subset cy) len
  exact uncovered _ alt (mem_outside.mpr ⟨ha,fun ac => uncovered _ val (sub (cy ac))⟩)

private theorem exchange (val : Family n d E X) (loopless : Loopless E)
    (m : x ∈ X) (hz : z < n) (zx : z ∉ X)
    (only : ∀ y, y ∈ neighbours x E → y ∉ X → y = z) :
    Family n d E (z :: X.erase x) := by
  refine ⟨⟨List.nodup_cons.mpr ⟨fun t => zx (List.erase_subset t),val.1.1.erase x⟩,
    List.cons_subset.mpr ⟨List.mem_range.mpr hz,List.erase_subset.trans val.1.2.1⟩,
    ?_,by simp⟩,?_⟩
  · have len := val.1.2.2.1
    have pos := List.length_pos_of_mem m
    rw [List.length_cons,List.length_erase_of_mem m]
    omega
  have meet (y : Nat) (adj : y ∈ neighbours x E) : y ∈ z :: X.erase x := by
    by_cases yx : y ∈ X
    · have ne : y ≠ x := by
        rintro rfl
        exact loopless _ _ ((adjacent.mp adj).elim id id) rfl
      exact .tail _ ((List.mem_erase_of_ne ne).mpr yx)
    exact List.mem_cons.mpr (.inl (only y adj yx))
  intro i j edge
  by_cases ix : i = x
  · subst i
    exact .inr (meet j (adjacent.mpr (.inl edge)))
  by_cases jx : j = x
  · subst j
    exact .inl (meet i (adjacent.mpr (.inr edge)))
  exact (val.2 _ _ edge).imp
    (fun im => .tail _ ((List.mem_erase_of_ne ix).mpr im))
    (fun jm => .tail _ ((List.mem_erase_of_ne jx).mpr jm))

private theorem contact (dom : Within (List.range n) E)
    (loopless : Loopless E) (val : Family n d E X)
    (ha : a < n) (uncovered : ∀ Z, Family n d E Z → a ∉ Z)
    (sub : K ⊆ X) (forced : ∀ Z, Family n d E Z → K ⊆ Z → X ⊆ Z)
    (m : x ∈ X) :
    1 ≤ degree E (outside n X) x ∧ (x ∉ K → 2 ≤ degree E (outside n X) x) := by
  let L := (neighbours x E).filter (fun y => y ∈ outside n X)
  change 1 ≤ L.length ∧ (x ∉ K → 2 ≤ L.length)
  have keep (y : Nat) (adj : y ∈ neighbours x E) (yx : y ∉ X) : y ∈ L := by
    have yr : y ∈ List.range n := (adjacent.mp adj).elim
      (fun e => (dom _ _ e).2) (fun e => (dom _ _ e).1)
    exact List.mem_filter.mpr ⟨adj,decide_eq_true
      (mem_outside.mpr ⟨List.mem_range.mp yr,yx⟩)⟩
  cases eq : L with
  | nil =>
    have alt := exchange val loopless m ha (uncovered _ val) (fun y adj yx => by
      have := keep _ adj yx; rw [eq] at this; contradiction)
    exact False.elim (uncovered _ alt (.head _))
  | cons z zs =>
    refine ⟨by simp,?_⟩
    intro xk
    apply Nat.le_of_not_gt
    intro short
    have left : zs.length = 0 := by rw [List.length_cons] at short; omega
    have onlyZ : L = [z] := by rw [eq,List.length_eq_zero_iff.mp left]
    have zl : z ∈ L := by simp [onlyZ]
    obtain ⟨hz,zx⟩ := mem_outside.mp (of_decide_eq_true (List.mem_filter.mp zl).2)
    have alt := exchange val loopless m hz zx (fun y adj yx =>
      List.mem_singleton.mp (onlyZ ▸ keep _ adj yx))
    have subset : K ⊆ z :: X.erase x := by
      intro i ik
      have ix : i ≠ x := by rintro rfl; exact xk ik
      exact .tail _ ((List.mem_erase_of_ne ix).mpr (sub ik))
    have hit := List.mem_cons.mp (forced _ alt subset m)
    exact hit.elim (fun e => zx (e ▸ m)) val.1.1.not_mem_erase

private theorem sum_contact {f : Nat → Nat} (nd : X.Nodup)
    (ok : ∀ x ∈ X, 1 ≤ f x ∧ (x ∉ K → 2 ≤ f x)) :
    2*X.length ≤ total X f + K.length := by
  let marked := fun y => decide (y ∈ K)
  have bound (Z : List Nat) (sub : Z ⊆ X) :
      2*Z.length ≤ total Z f + (Z.filter marked).length := by
    induction Z with
    | nil => simp
    | cons y Z ih =>
      have h := ok _ (sub (.head _))
      have rest := ih (List.cons_subset.mp sub).2
      have eq : total (y :: Z) f = f y + total Z f := rfl
      rw [eq,List.length_cons,List.filter_cons]
      clear eq
      unfold marked at rest
      by_cases yk : y ∈ K
      · simp [marked,yk]
        omega
      · have hi := h.2 yk
        simp [marked,yk]
        omega
  have nd' : (X.filter marked).Nodup := List.Pairwise.filter _ nd
  have short := nd'.length_le_of_subset (l₂ := K)
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  exact Nat.le_trans (bound _ (fun _ m => m)) (Nat.add_le_add_left short _)

private theorem cost (dom : Within (List.range n) E)
    (loopless : Loopless E) (ha : a < n)
    (uncovered : ∀ Z, Family n d E Z → a ∉ Z)
    (s : Isolates (Family n d E) ((n-d+1)/2) h)
    (q : Nat) :
    4*d + 2*((n-d+1)/2) + 2*(d*q) ≤
    2*(E.length+h)+(n-d-1)*(q*(q+1)) := by
  obtain ⟨K,X,val,sub,le,forced⟩ := s
  have insideX := turan loopless val.1.1
    (r := n-d-1) (fun _ nd sy iy => inside dom val ha uncovered nd sy iy) q
  have cross := sum_contact (K:=K) (f:=degree E (outside n X)) val.1.1
    (fun _ m => contact dom loopless val ha uncovered sub forced m)
  have both := incidence (G:=outside n X) loopless val.1.1
    (fun _ m v => (mem_outside.mp v).2 m)
  rw [val.1.2.2.1] at insideX cross
  omega

private theorem extend (inv : ∀ X, Family n (d+1) E X → P X) :
    Open n [] (Family n d E) P := by
  intro X val x hn miss _
  apply inv
  refine ⟨⟨List.nodup_cons.mpr ⟨miss,val.1.1⟩,
    List.cons_subset.mpr ⟨List.mem_range.mpr hn,val.1.2.1⟩,
    by simp [val.1.2.2.1],by simp⟩,?_⟩
  intro i j e
  exact (val.2 _ _ e).imp (fun m => .tail _ m) (fun m=> .tail _ m)

/-- Follow positive answers until no d-cover of the positive graph
    can meet the next query. The remaining subtree distinguishes
    every set formed by adding one vertex to any d-cover. -/
private theorem walk (t : Tree n h P) (many : d+2 ≤ n)
    (dom : Within (List.range n) E) (loopless : Loopless E)
    (live : ∃ X, Family n d E X)
    (inv : ∀ X, Family n (d+1) E X → P X)
    (q : Nat) :
    4*d + 2*((n-d+1)/2) + 2*(d*q) ≤
    2*(E.length+h)+(n-d-1)*(q*(q+1)) := by
  induction t generalizing E with
  | leaf one =>
    obtain ⟨X,f⟩ := live
    exact False.elim (not_leaf one f (by simp [f.1.2.2.1]; omega) (extend inv))
  | @ask h P a b ha hb ne no yes _ ihYes =>
    by_cases can : ∃ X, Family n d ((a,b)::E) X
    · have dom' : Within (List.range n) ((a,b)::E) := by
        intro i j m
        rcases List.mem_cons.mp m with eq |old
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact ⟨List.mem_range.mpr ha,List.mem_range.mpr hb⟩
        · exact dom _ _ old
      have neat : Loopless ((a,b)::E) := by
        intro i j m
        rcases List.mem_cons.mp m with eq |old
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact ne
        · exact loopless _ _ old
      have inv' : ∀ X, Family n (d+1) ((a,b)::E) X → P X ∧ Touch [a,b] X := by
        intro X f
        exact ⟨inv X ⟨f.1, fun i j m => f.2 _ _ (.tail _ m)⟩,pair_hit.mpr (f.2 _ _ (.head _))⟩
      have ans := ihYes dom' neat can inv'
      rw [List.length_cons] at ans
      omega
    · have missed : ∀ Z, Family n d E Z → a ∉ Z := by
        intro Z f az
        apply can
        refine ⟨Z, f.1, ?_⟩
        intro i j m
        rcases List.mem_cons.mp m with eq|prev
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact .inl az
        · exact f.2 _ _ prev
      have solve : Tree n (h+1) P := .ask a b ha hb ne no yes
      refine cost dom loopless ha missed ?_ q
      refine extract (k:=n-d) (R:=[]) solve live ?_ (by omega) (extend inv)
      intro X f
      simp [f.1.2.2.1]
      omega

end Shadow

/-- Dual form of the shadow bound. Maximizing over natural q yields
    h ≥ 2d + ⌊(n-d)/2⌋ - 1 + S(d-1,n-d), where S is the sum of
    binomial coefficients of the balanced partition. -/
theorem shadow_lower {n d h : Nat} (hd : 1 ≤ d) (dn : d < n)
    (s : Solvable n d h) (q : Nat) :
    4*d+2*((n-d)/2)+2*q*(d-1) ≤ 2*h+2+(n-d)*q*(q+1) := by
  cases d with
  | zero => omega
  | succ k =>
    have live : ∃ X, Shadow.Family n k [] X := by
      refine ⟨List.range k,⟨List.nodup_range,?_,List.length_range,by simp⟩,by simp [Cover]⟩
      exact fun _ m => List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp m) (by omega))
    have le := Shadow.walk (d:=k) s (by omega) (by simp [Within]) (by simp [Loopless])
      live (fun _ f => f.1) q
    rw [List.length_nil, Nat.zero_add,show n-k-1 = n-(k+1) by omega] at le
    rw [Nat.mul_assoc (n-(k+1)),show k+1-1=k by omega, Nat.mul_assoc 2 q, Nat.mul_comm q k]
    omega

#print axioms shadow_lower

end HHW.ExactPairs
