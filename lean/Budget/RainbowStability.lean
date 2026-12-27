import Budget.RainbowNearPeel

/-!
# Stability for the integer supporting lines of Turán's bound

On X consider a simple graph with independence number at most r.
The doubled slack at an integer q is
  S = ∑ deg_X + r q(q+1) − 2q |X|.
If S + 2 < 2q, the minimum-degree closed-neighbourhood procedure
partitions X into r cliques. All slack comes from the deviations of
their sizes from q and q+1 and from edges between different cliques.

In addition, an independent set of size r can avoid any prescribed
list F of vertices satisfying 2|F| + S < 2q.
-/

namespace HHW.ExactPairs.Rainbow.Stability
open Graph Near

variable {G : Graph.Edges} {X A B T Y F : Labels} {C : Groups}
  {u v r q : Nat}

/-! ## Counting incidences in arbitrary induced subgraphs -/

def incidences (G : Graph.Edges) (A B : Labels) := total A (degree G B)

theorem total_add (X : Labels) (f g : Nat → Nat) :
    total X (fun i => f i + g i) = total X f + total X g := by
  induction X with
  | nil => rfl
  | cons i X ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

private theorem total_const (X : Labels) (k : Nat) :
    total X (fun _ => k) = X.length*k := by
  induction X with
  | nil => simp [total]
  | cons i X ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

private theorem transpose_sum (A B : Labels) (f : Nat → Nat → Nat) :
    total A (fun i => total B (f i)) = total B (fun j => total A (fun i => f i j)) := by
  induction A with
  | nil =>
    change 0 = total B (fun _ => 0)
    rw [total_const,Nat.mul_zero]
  | cons i A ih =>
    change total B (f i) + total A (fun a => total B (f a)) =
      total B (fun j => f i j + total A (fun a => f a j))
    rw [ih,total_add]

private def indicator (G : Graph.Edges) (i j : Nat) :=
  if j ∈ neighbours i G then 1 else 0

private theorem degree_count (simple : ∀ u, (neighbours u G).Nodup) (nb : B.Nodup)
    (i : Nat) : degree G B i = total B (indicator G i) := by
  let M := (neighbours i G).filter (fun j => decide (j ∈ B))
  let N := B.filter (fun j => decide (j ∈ neighbours i G))
  have per : M.Perm N := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (simple i))
      (List.Pairwise.filter _ nb)).mpr
    intro j
    simp [and_comm]
  change M.length = _
  rw [per.length_eq]
  suffices ∀ D : Labels, (D.filter (fun j => decide (j ∈ neighbours i G))).length =
      total D (indicator G i) from this B
  intro D
  induction D with
  | nil => rfl
  | cons j D ih =>
    by_cases edge : j ∈ neighbours i G <;>
      simp [edge,total,indicator] at ih ⊢ <;> omega

theorem transpose (simple : ∀ u, (neighbours u G).Nodup)
    (na : A.Nodup) (nb : B.Nodup) :
    incidences G A B = incidences G B A := by
  have eq : degree G B = fun i => total B (indicator G i) :=
    funext (degree_count simple nb)
  have eq' : degree G A = fun j => total A (fun i => indicator G i j) := by
    funext j
    rw [degree_count simple na]
    have same : indicator G j = fun i => indicator G i j := by
      funext i
      unfold indicator
      have iff : i ∈ neighbours j G ↔ j ∈ neighbours i G := ⟨adj_symm,adj_symm⟩
      simp [iff]
    rw [same]
  unfold incidences
  rw [eq,eq',transpose_sum]

private theorem split_left (G : Graph.Edges) (perm : (A++B).Perm X) (Y : Labels) :
    incidences G X Y = incidences G A Y + incidences G B Y := by
  have eq := (perm.map (degree G Y)).sum_nat
  simpa only [incidences,total,List.map_append,List.sum_append] using eq.symm

theorem split_right (simple : ∀ u, (neighbours u G).Nodup)
    (perm : (A++B).Perm X) (nd : X.Nodup) (ny : Y.Nodup) :
    incidences G Y X = incidences G Y A + incidences G Y B := by
  obtain ⟨na,nb,_⟩ := nodup_split (perm.symm.nodup nd)
  rw [transpose simple ny nd,split_left G perm,transpose simple na ny,transpose simple nb ny]

private theorem max_degree (loopless : Loopless G)
    (simple : ∀ u, (neighbours u G).Nodup) (ux : u ∈ X) :
    degree G X u + 1 ≤ X.length := by
  let N := (neighbours u G).filter (fun v => decide (v ∈ X))
  have out : u ∉ neighbours u G :=
    fun loop => loopless _ _ ((adjacent.mp loop).elim id id) rfl
  have nd : (u :: N).Nodup := List.nodup_cons.mpr
    ⟨by simp [N,out],List.Pairwise.filter _ (simple u)⟩
  have sub : u :: N ⊆ X := List.cons_subset.mpr
    ⟨ux,fun _ m => of_decide_eq_true (List.mem_filter.mp m).2⟩
  exact nd.length_le_of_subset sub

theorem max_internal (loopless : Loopless G)
    (simple : ∀ u, (neighbours u G).Nodup) (T : Labels) :
    incidences G T T + T.length ≤ T.length*T.length := by
  have le := (Turan.total_compare (B := T) (f := fun i => degree G T i + 1)
    (g := fun _ => T.length) (fun _ m => max_degree loopless simple m)).1
  rwa [total_add _ (degree G T) (fun _ => 1),total_const,Nat.mul_one,total_const] at le

theorem separate (simple : ∀ u, (neighbours u G).Nodup)
    (perm : (A++B).Perm X) (nd : X.Nodup) :
    incidences G X X = incidences G A A + incidences G B B + 2*incidences G A B := by
  obtain ⟨na,nb,_⟩ := nodup_split (perm.symm.nodup nd)
  rw [split_left G perm,split_right simple perm nd na,split_right simple perm nd nb,
    transpose simple nb na]
  omega

/-- Remove Y from the front block, leaving T. All incidences except
    those internal to B are accounted for by the two smaller blocks. -/
private theorem identity (simple : ∀ u, (neighbours u G).Nodup)
    (perm : (A++B).Perm X) (front : (T++Y).Perm A) (nd : X.Nodup) :
    incidences G X X + incidences G T T =
      incidences G B B + 2*incidences G T X + 2*incidences G Y B + incidences G Y Y := by
  obtain ⟨na,_,_⟩ := nodup_split (perm.symm.nodup nd)
  obtain ⟨nt,_,_⟩ := nodup_split (front.symm.nodup na)
  rw [separate simple perm nd,separate simple front na,split_left G front,
    split_right simple perm nd nt,split_right simple front na nt]
  omega

/-! ## Slack accounting -/

/-- Twice the excess number of induced edges over the supporting line. -/
def slack (G : Graph.Edges) (X : Labels) (r q : Nat) :=
  incidences G X X + r*(q*(q+1)) - (X.length*q+X.length*q)

/-- The doubled imbalance contributed by a clique of size s. -/
def offset (s q : Nat) := s*s+q*(q+1) - (s*q+s*q+s)

theorem offset_formula (s q : Nat) :
    s*s+q*(q+1) = s*q+s*q+s+offset s q ∧
    2*q ≤ 2*s+offset s q ∧ 2*s ≤ 2*q+2+offset s q := by
  unfold offset
  by_cases le : s ≤ q
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
    have sz : z ≤ z*z := by
      by_cases pos : 1 ≤ z
      · have := Nat.mul_le_mul_right z pos
        omega
      omega
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_comm z s]
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (by omega : q+1 ≤ s)
    have sz : z ≤ z*z := by
      by_cases pos : 1 ≤ z
      · have := Nat.mul_le_mul_right z pos
        omega
      omega
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm z q]
    omega

private theorem slack_formula (loopless : Loopless G) (nd : X.Nodup)
    (bound : Support G X r) (q : Nat) :
    incidences G X X + r*(q*(q+1)) = X.length*q+X.length*q+slack G X r q := by
  have := Graph.turan loopless nd bound q
  unfold slack incidences
  omega

private theorem split_slack (loopless : Loopless G) (nd : X.Nodup)
    (bound : Support G X (r+1)) (p : Peel G X A B r) (q : Nat) :
    incidences G X X + A.length + offset A.length q + slack G B r q =
      incidences G B B + A.length*A.length + slack G X (r+1) q := by
  obtain ⟨_,nb,_⟩ := nodup_split (p.perm.symm.nodup nd)
  have eq := slack_formula loopless nd bound q
  have eq' := slack_formula loopless nb p.small q
  have off := (offset_formula A.length q).1
  have len := p.perm.length_eq
  rw [List.length_append] at len
  have mul : X.length*q = A.length*q + B.length*q := by rw [← len,Nat.add_mul]
  rw [Nat.succ_mul] at eq
  omega

private theorem minus_perm (nd : A.Nodup) (ny : Y.Nodup) (sub : Y ⊆ A) :
    (minus A Y ++ Y).Perm A := by
  have nm : (minus A Y).Nodup := List.Pairwise.filter _ nd
  have dis : Avoid (minus A Y) Y := fun _ m => (mem_minus.mp m).2
  apply (List.perm_ext_iff_of_nodup (dis.nd nm ny) nd).mpr
  intro i
  rw [List.mem_append,mem_minus]
  exact ⟨fun m => m.elim And.left (fun y => sub y),
    fun ia => if iy : i ∈ Y then .inr iy else .inl ⟨ia,iy⟩⟩

/-- A subset Y of A sends at most (local slack + |Y|(|Y|−1))/2
    edges into B. Only singleton and two-element subsets are needed. -/
theorem cut_bound (loopless : Loopless G) (simple : ∀ u, (neighbours u G).Nodup)
    (nd : X.Nodup) (bound : Support G X (r+1)) (p : Peel G X A B r)
    (ny : Y.Nodup) (sub : Y ⊆ A) (q : Nat) :
    2*incidences G Y B + offset A.length q + slack G B r q + Y.length ≤
      slack G X (r+1) q + Y.length*Y.length := by
  obtain ⟨na,_,_⟩ := nodup_split (p.perm.symm.nodup nd)
  let T := minus A Y
  have inc : T ⊆ A := fun _ m => (mem_minus.mp m).1
  have order : (T++Y).Perm A := minus_perm na ny sub
  have eq := identity simple p.perm order nd
  have top := max_internal loopless simple T
  have low : T.length*A.length ≤ incidences G T X + T.length :=
    Turan.total_lower (fun i m => p.dense i (inc m))
  have cost := split_slack loopless nd bound p q
  have sz := order.length_eq
  rw [List.length_append] at sz
  have square : A.length*A.length + T.length*T.length =
      T.length*A.length + T.length*A.length + Y.length*Y.length := by
    rw [← sz]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm Y.length T.length]
    omega
  omega

private theorem block_size (loopless : Loopless G)
    (simple : ∀ u, (neighbours u G).Nodup) (nd : X.Nodup)
    (bound : Support G X (r+1)) (p : Peel G X A B r) (q : Nat) :
    offset A.length q + slack G B r q ≤ slack G X (r+1) q ∧
    2*q + slack G B r q ≤ 2*A.length + slack G X (r+1) q ∧
    2*A.length + slack G B r q ≤ 2*q+2 + slack G X (r+1) q := by
  have cap := cut_bound loopless simple nd bound p (Y := []) (by simp) (by simp) q
  rw [List.length_nil] at cap
  have off := offset_formula A.length q
  omega

private theorem clique_cost (loopless : Loopless G)
    (simple : ∀ u, (neighbours u G).Nodup) (nd : X.Nodup)
    (bound : Support G X (r+1)) (p : Peel G X A B r) (cl : Complete G A) (q : Nat) :
    offset A.length q + 2*incidences G A B + slack G B r q = slack G X (r+1) q := by
  obtain ⟨na,_,_⟩ := nodup_split (p.perm.symm.nodup nd)
  have lo : A.length*A.length ≤ incidences G A A + A.length :=
    Turan.total_lower (fun i m => full_bound na (List.Subset.refl A) cl (u:=i) m)
  have hi := max_internal loopless simple A
  have eq := separate simple p.perm nd
  have := split_slack loopless nd bound p q
  omega

/-! ## Independent sets avoiding a prescribed list -/

def Robust (G : Graph.Edges) (X : Labels) (r q : Nat) :=
  ∀ F : Labels, 2*F.length + slack G X r q < 2*q →
    ∃ Y : Labels, Y.Nodup ∧ Y ⊆ X ∧ Y.length=r ∧ Independent G Y ∧ Avoid Y F

private def into (G : Graph.Edges) (B : Labels) (u : Nat) :=
  (neighbours u G).filter (fun y => decide (y ∈ B))

private theorem into_length (G : Graph.Edges) (B : Labels) (u : Nat) :
    (into G B u).length = degree G B u := rfl

private theorem into_mem (vb : v ∈ B) (adj : v ∈ neighbours u G) :
    v ∈ into G B u := List.mem_filter.mpr ⟨adj,decide_eq_true vb⟩

private theorem empty_zero (loopless : Loopless G) (bound : Support G X 0) :
    X = [] := by
  cases X with
  | nil => rfl
  | cons x X =>
    have ind : Independent G [] := by simp [Independent]
    have le := bound [x] (by simp) (by simp)
      (ind.cons loopless (by simp))
    simp at le

private theorem active (small : slack G X (r+1) q < 2*q) : X ≠ [] := by
  intro eq
  subst X
  have two := Nat.mul_le_mul_left q (by omega : 2 ≤ q+1)
  rw [Nat.mul_comm q 2] at two
  simp only [slack,incidences,total,List.map_nil,List.sum_nil,Nat.zero_add,List.length_nil,
    Nat.zero_mul,Nat.add_zero,Nat.sub_zero,Nat.succ_mul] at small
  omega

/-- Any forbidden list costing less than the residual allowance leaves
    an independent set meeting the independence bound. -/
theorem robust (loopless : Loopless G) (simple : ∀ u, (neighbours u G).Nodup)
    (nd : X.Nodup) (bound : Support G X r) (q : Nat) : Robust G X r q := by
  induction r generalizing X with
  | zero =>
    rw [empty_zero loopless bound]
    intro F _
    exact ⟨[],by simp [Independent,Avoid]⟩
  | succ r ih =>
    intro F cap
    obtain ⟨A,B,p⟩ := peel (active (by omega : slack G X (r+1) q < 2*q))
      loopless nd bound
    obtain ⟨na,nb,dis⟩ := nodup_split (p.perm.symm.nodup nd)
    have width := (block_size loopless simple nd bound p q).2.1
    have pick : ∃ x ∈ A, x ∉ F := by
      apply Classical.byContradiction
      intro no
      have sub : A ⊆ F := fun x hx => Classical.byContradiction
        (fun out => no ⟨x,hx,out⟩)
      have := na.length_le_of_subset sub
      omega
    obtain ⟨x,hx,out⟩ := pick
    have cut := cut_bound loopless simple nd bound p (Y := [x])
      (by simp) (by simp [hx]) q
    simp only [incidences,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,List.length_cons,List.length_nil] at cut
    have room : 2*(F ++ into G B x).length + slack G B r q < 2*q := by
      rw [List.length_append,into_length]
      omega
    obtain ⟨Y,ny,sub,len,ind,free⟩ := ih nb p.small _ room
    have xy : x ∉ Y := fun m => dis x hx (sub m)
    refine ⟨x :: Y,List.nodup_cons.mpr ⟨xy,ny⟩,?_,by simp [len],?_,?_⟩
    · apply List.Subset.trans _ p.perm.subset
      exact List.cons_subset.mpr ⟨List.mem_append.mpr (.inl hx),
        sub.trans (List.subset_append_right ..)⟩
    · apply ind.cons loopless
      intro y hy adj
      exact free _ hy (List.mem_append.mpr (.inr (into_mem (sub hy) adj)))
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact out
      · exact fun h => free y m (List.mem_append.mpr (.inl h))

/-- A missing pair would leave enough independent vertices on the
    far side to extend the pair to a set of size r+2. -/
theorem peel_complete (loopless : Loopless G)
    (simple : ∀ u, (neighbours u G).Nodup) (nd : X.Nodup)
    (bound : Support G X (r+1)) (p : Peel G X A B r)
    (cap : slack G X (r+1) q + 2 < 2*q) : Complete G A := by
  obtain ⟨_,nb,dis⟩ := nodup_split (p.perm.symm.nodup nd)
  intro u hu v hv ne
  apply Classical.byContradiction
  intro missing
  have cut := cut_bound loopless simple nd bound p (Y := [u,v])
    (by simp [ne]) (by simp [hu,hv]) q
  simp only [incidences,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,List.length_cons,List.length_nil] at cut
  have room : 2*(into G B u ++ into G B v).length + slack G B r q < 2*q := by
    rw [List.length_append,into_length,into_length]
    omega
  obtain ⟨Y,ny,yb,ly,ind,free⟩ := robust loopless simple nb p.small q _ room
  have cu : ∀ y ∈ Y, y ∉ neighbours u G := fun y hy adj =>
    free _ hy (List.mem_append.mpr (.inl (into_mem (yb hy) adj)))
  have cv : ∀ y ∈ Y, y ∉ neighbours v G := fun y hy adj =>
    free _ hy (List.mem_append.mpr (.inr (into_mem (yb hy) adj)))
  have n : (u :: v :: Y).Nodup := List.nodup_cons.mpr
    ⟨fun m => (List.mem_cons.mp m).elim ne (fun h => dis _ hu (yb h)),
      List.nodup_cons.mpr ⟨fun m => dis _ hv (yb m),ny⟩⟩
  have inc : u :: v :: Y ⊆ X := by
    apply List.Subset.trans _ p.perm.subset
    exact List.cons_subset.mpr ⟨List.mem_append.mpr (.inl hu),
      List.cons_subset.mpr ⟨List.mem_append.mpr (.inl hv),
        yb.trans (List.subset_append_right ..)⟩⟩
  have big : Independent G (u :: v :: Y) := by
    apply (ind.cons loopless cv).cons loopless
    intro z m
    rcases List.mem_cons.mp m with rfl | zy
    · exact missing
    · exact cu z zy
  have le := bound _ n inc big
  rw [List.length_cons,List.length_cons,ly] at le
  omega

/-! ## The exact partition and vertices with no external neighbours -/

/-- The doubled sum of size penalties and inter-block edge counts. -/
def cost (G : Graph.Edges) (q : Nat) : Groups → Nat
  | [] => 0
  | A :: C => offset A.length q + 2*incidences G A C.flatten + cost G q C

/-- Each block has a vertex whose entire neighbourhood in X lies in
    the block, even after excluding any prescribed short list. -/
def Private (G : Graph.Edges) (X H : Labels) (s q : Nat) :=
  ∀ F : Labels, 2*F.length+s < 2*q →
    ∃ i ∈ H, i ∉ F ∧ ∀ j ∈ X, j ∈ neighbours i G → j ∈ H

structure Partition (G : Graph.Edges) (X : Labels) (r q : Nat) (C : Groups) : Prop where
  perm : C.flatten.Perm X
  count : C.length = r
  cliques : ∀ H ∈ C, Complete G H
  account : cost G q C = slack G X r q
  sizes : ∀ H ∈ C, offset H.length q ≤ slack G X r q
  privateVertices : ∀ H ∈ C, Private G X H (slack G X r q) q

private theorem frontier_bound (simple : ∀ u, (neighbours u G).Nodup)
    (nd : X.Nodup) (perm : (A++B).Perm X) :
    (frontier G A B).length ≤ incidences G A B ∧
    (frontier G B A).length ≤ incidences G A B := by
  obtain ⟨na,nb,dis⟩ := nodup_split (perm.symm.nodup nd)
  have ax := (List.subset_append_left _ _).trans perm.subset
  have bx := (List.subset_append_right _ _).trans perm.subset
  have fa := frontier_cost simple ax bx dis.symm
  have fb := frontier_cost simple bx ax dis
  change incidences G A A + _ ≤ incidences G A X at fa
  change incidences G B B + _ ≤ incidences G B X at fb
  rw [split_right simple perm nd na] at fa
  rw [split_right simple perm nd nb,transpose simple nb na] at fb
  omega

private theorem private_head (nd : X.Nodup) (perm : (A++B).Perm X)
    (fa : (frontier G A B).length ≤ incidences G A B)
    (budget : offset A.length q + 2*incidences G A B + slack G B r q =
      slack G X (r+1) q) : Private G X A (slack G X (r+1) q) q := by
  obtain ⟨na,_,_⟩ := nodup_split (perm.symm.nodup nd)
  intro F room
  have width := (offset_formula A.length q).2.1
  have pick : ∃ i ∈ A, i ∉ F ++ frontier G A B := by
    apply Classical.byContradiction
    intro no
    have sub : A ⊆ F ++ frontier G A B := fun i hi =>
      Classical.byContradiction (fun out => no ⟨i,hi,out⟩)
    have := na.length_le_of_subset sub
    rw [List.length_append] at this
    omega
  obtain ⟨i,ia,free⟩ := pick
  refine ⟨i,ia,fun m => free (List.mem_append.mpr (.inl m)),?_⟩
  intro j jx adj
  rcases List.mem_append.mp (perm.symm.subset jx) with ja | jb
  · exact ja
  · exact False.elim (free (List.mem_append.mpr (.inr
      (mem_frontier.mpr ⟨ia,j,jb,adj_symm adj⟩))))

private theorem private_tail {H : Labels} (perm : (A++B).Perm X)
    (fb : (frontier G B A).length ≤ incidences G A B)
    (budget : offset A.length q + 2*incidences G A B + slack G B r q =
      slack G X (r+1) q)
    (sub : H ⊆ B) (tail : Private G B H (slack G B r q) q) :
    Private G X H (slack G X (r+1) q) q := by
  intro F room
  have fit : 2*(F ++ frontier G B A).length + slack G B r q < 2*q := by
    rw [List.length_append]
    omega
  obtain ⟨i,ih,free,inside⟩ := tail _ fit
  refine ⟨i,ih,fun m => free (List.mem_append.mpr (.inl m)),?_⟩
  intro j jx adj
  rcases List.mem_append.mp (perm.symm.subset jx) with ja | jb
  · exact False.elim (free (List.mem_append.mpr (.inr
      (mem_frontier.mpr ⟨sub ih,j,ja,adj_symm adj⟩))))
  · exact inside j jb adj

private theorem incidences_perm (G : Graph.Edges) (A : Labels) (perm : T.Perm B) :
    incidences G A T = incidences G A B := by
  have eq : degree G T = degree G B := by
    funext i
    unfold degree
    have pred : (fun j => decide (j ∈ T)) = (fun j => decide (j ∈ B)) := by
      funext j
      simp [perm.mem_iff]
    rw [pred]
  unfold incidences
  rw [eq]

/-- Below the q−1 edge threshold the supporting-line slack is precisely
    the cost of a partition into r cliques. -/
theorem stable (loopless : Loopless G) (simple : ∀ u, (neighbours u G).Nodup)
    (nd : X.Nodup) (bound : Support G X r) (cap : slack G X r q + 2 < 2*q) :
    ∃ C : Groups, Partition G X r q C := by
  induction r generalizing X with
  | zero =>
    rw [empty_zero loopless bound]
    exact ⟨[],by constructor <;> simp [cost,slack,incidences,total]⟩
  | succ r ih =>
    obtain ⟨A,B,p⟩ := peel (active (by omega : slack G X (r+1) q < 2*q))
      loopless nd bound
    obtain ⟨_,nb,_⟩ := nodup_split (p.perm.symm.nodup nd)
    have cl := peel_complete loopless simple nd bound p cap
    have price := clique_cost loopless simple nd bound p cl q
    obtain ⟨C,rest⟩ := ih nb p.small (by omega)
    obtain ⟨fa,fb⟩ := frontier_bound simple nd p.perm
    refine ⟨A::C,?_,?_,?_,?_,?_,?_⟩
    · rw [List.flatten_cons]
      exact (rest.perm.append_left A).trans p.perm
    · rw [List.length_cons,rest.count]
    · intro H m
      rcases List.mem_cons.mp m with rfl | h
      · exact cl
      · exact rest.cliques _ h
    · rw [cost,rest.account,incidences_perm G A rest.perm]
      exact price
    · intro H m
      rcases List.mem_cons.mp m with rfl | h
      · omega
      · have := rest.sizes H h
        omega
    · intro H m
      rcases List.mem_cons.mp m with rfl | h
      · exact private_head nd p.perm fa price
      · exact private_tail p.perm fb price
          (fun i hi => rest.perm.subset (List.mem_flatten.mpr ⟨H,h,hi⟩))
          (rest.privateVertices H h)

#print axioms cut_bound
#print axioms robust
#print axioms peel_complete
#print axioms stable

end HHW.ExactPairs.Rainbow.Stability
