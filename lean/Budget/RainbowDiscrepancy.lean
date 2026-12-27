import Budget.RainbowOverlap

/-!
# Comparing the two supporting-line slacks

A weighted peeling on the early residual graph is compared to an
ordinary peeling on the terminal one. The resulting inequality holds
for arbitrary excesses and allows different integral slopes.
-/

namespace HHW.ExactPairs.Rainbow.Discrepancy
open Graph Near Stability Marked

private theorem square (x y : Nat) : 2*x*y ≤ x*x+y*y := by
  by_cases le : x ≤ y
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm z x,Nat.mul_assoc 2]
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm z y,Nat.mul_assoc 2]
    omega


/-- Complete two squares. The virtual extra vertex in an early block
    may be absent or present, reflected in x=0 or x=1. -/
theorem quadratic {s t q x p : Nat} (hq : 1 ≤ q) (hp : p ≤ 2*q) (hx : x ≤ 1) :
    62*(q*q) + 12*p + 63*(s*t) ≤
      126*(offset (s+x) q + 2*offset t p + s*s) + 32*(q*p) + 4*(p*p) + 78*q + 72 := by
  have one := (offset_formula (s+x) q).1
  have two := (offset_formula t p).1
  rcases (by omega : x=0 ∨ x=1) with rfl | rfl
  · have first := square (8*s) (4*q+2+t)
    have second := square (63*t) (64*p+4*q+34)
    grind
  · have first := square (8*s+2) (4*q+t)
    have second := square (63*t) (64*p+4*q+30)
    grind

variable {G K : Graph.Edges} {X Y Z C : Labels} {g p q : Nat}
  {P : Steps} {w : Nat → Nat} {e : Entry}

private theorem one_penalty (m : e ∈ P) (w : Nat → Nat) (q : Nat) :
    offset (mass w e) q ≤ penalty w q P := by
  induction P with
  | nil => simp at m
  | cons i P ih =>
    change _ ≤ offset (mass w i) q + penalty w q P
    rcases List.mem_cons.mp m with rfl | n
    · omega
    · have := ih n
      omega

private theorem one_loss (m : e ∈ P) (G : Graph.Edges) :
    missing G e.2 ≤ losses G P := by
  induction P with
  | nil => simp at m
  | cons i P ih =>
    change _ ≤ missing G i.2 + losses G P
    rcases List.mem_cons.mp m with rfl | n
    · omega
    · have := ih n
      omega

/-- The sets compared by the two graphs may overlap arbitrarily.
    Only the early vertices left after removing the independent set Z
    must belong to the terminal region X. -/
theorem two_graphs
    (loop : Loopless G) (late : Loopless K)
    (simple : ∀ i, (neighbours i G).Nodup) (clean : ∀ i, (neighbours i K).Nodup)
    (old : ∀ i j, j ∈ neighbours i G → j ∈ neighbours i K)
    (ny : Y.Nodup) (nx : X.Nodup) (part : (Z++C).Perm Y)
    (sub : C ⊆ X) (ind : Independent G Z)
    (bound : Support G Y g) (terminal : Support K X (g-1))
    (hg : 1 ≤ g) (hq : 1 ≤ q) (hp : p ≤ 2*q) :
    31*(q*q) + 6*p ≤ 63*slack G Y g q + 126*slack K X (g-1) p +
      16*(q*p) + 2*(p*p) + 39*q + 36 := by
  obtain ⟨nz,nc,_⟩ := nodup_split (part.symm.nodup ny)
  have size := bound Z nz ((List.subset_append_left ..).trans part.subset) ind
  obtain ⟨P,t,low,early⟩ := Terminal.localized_charged size loop simple ny part ind bound q
  let w := Terminal.contactFlag G Z
  have paid : penalty w q P + losses G P + (g-P.length)*(q*(q-1)) ≤ slack G Y g q := by
    rw [Nat.mul_assoc 2 Y.length q] at early
    unfold slack incidences w
    omega
  by_cases below : P.length < g
  · have short := Nat.mul_le_mul_right (q*(q-1)) (by omega : 1 ≤ g-P.length)
    have sq := Nat.mul_le_mul_left q hq
    have pq := Nat.mul_le_mul_right p hq
    rw [Nat.mul_one] at sq
    rw [Nat.mul_sub,Nat.mul_one] at short
    rw [Nat.mul_sub,Nat.mul_one] at paid
    omega
  obtain ⟨D,l⟩ := Marked.peel late clean nx (w:=fun _ => 0) (by simp)
  obtain ⟨len,charge⟩ := exposure late clean nx terminal l p
  have live : ∀ A ∈ groups P, A ≠ [] := by
    intro A a
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp a
    exact List.ne_nil_of_mem (t.stars _ m).1
  have gap : (groups D).length < (groups P).length := by
    simp only [groups,List.length_map]
    omega
  obtain ⟨A,a,H,h,spend⟩ := unavoidable loop simple clean old nx
    (D:=groups D) l.perm (C:=groups P) (t.perm.symm.nodup nc)
    (t.perm.subset.trans sub) live gap
  obtain ⟨i,im,rfl⟩ := List.mem_map.mp a
  obtain ⟨j,jm,rfl⟩ := List.mem_map.mp h
  have earlyP := one_penalty im w q
  have earlyM := one_loss im G
  have lateP := one_penalty jm (fun _ => 0) p
  have binary : w i.1 ≤ 1 := by unfold w Terminal.contactFlag; split <;> omega
  have needed := quadratic (s:=i.2.length) (t:=j.2.length) hq hp binary
  unfold mass at earlyP lateP
  rw [Nat.add_zero] at lateP
  omega

/-- The common-slope inequality, in doubled excesses. -/
theorem same_slope
    (loop : Loopless G) (late : Loopless K)
    (simple : ∀ i, (neighbours i G).Nodup) (clean : ∀ i, (neighbours i K).Nodup)
    (old : ∀ i j, j ∈ neighbours i G → j ∈ neighbours i K)
    (ny : Y.Nodup) (nx : X.Nodup) (part : (Z++C).Perm Y)
    (sub : C ⊆ X) (ind : Independent G Z)
    (bound : Support G Y g) (terminal : Support K X (g-1))
    (hg : 1 ≤ g) (hq : 1 ≤ q) :
    13*(q*q) ≤ 63*slack G Y g q + 126*slack K X (g-1) q + 33*q + 36 := by
  have := two_graphs (p:=q) loop late simple clean old ny nx part sub ind
    bound terminal hg hq (by omega)
  omega

#print axioms quadratic
#print axioms two_graphs
#print axioms same_slope

end HHW.ExactPairs.Rainbow.Discrepancy
