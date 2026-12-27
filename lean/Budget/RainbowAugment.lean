import Budget.RainbowStability
import Budget.RainbowNearFormula

/-!
# A two-clique decomposition with one additional vertex

Attach a new vertex to precisely the marked members of M. The
unmarked members form a clique, so the new graph still has
independence number at most two. Low slack now forces two cliques,
one containing the new vertex.
-/

namespace HHW.ExactPairs.Rainbow.Terminal

open Graph Near Stability

variable {G K : Graph.Edges} {M U T I J : Labels} {x u v q : Nat}

private theorem below_sum {L : Labels} (m : u ∈ L) : u ≤ L.sum := by
  induction L with
  | nil => contradiction
  | cons v L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with rfl | m
    · omega
    have := ih m
    omega

private theorem new_label (G : Graph.Edges) (M : Labels) :
    ∃ x, x ∉ M ∧ neighbours x G = [] := by
  let L := M++G.map Prod.fst++G.map Prod.snd
  let x := L.sum+1
  have skip : x ∉ L := fun m => Nat.not_succ_le_self _ (below_sum m)
  refine ⟨x,fun m => skip (List.mem_append_left _ (List.mem_append_left _ m)),?_⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨v,vm⟩ := List.exists_mem_of_ne_nil _ ne
  rcases adjacent.mp vm with h | h
  · exact skip (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(x,v),h,rfl⟩)))
  exact skip (List.mem_append_right _
    (List.mem_map.mpr ⟨(v,x),h,rfl⟩))

private def added (G : Graph.Edges) (x : Nat) (T : Labels) : Graph.Edges :=
  T.map (fun y => (x,y)) ++ G

private theorem added_edge :
    v ∈ neighbours u (added G x T) ↔
      v ∈ neighbours u G ∨ u=x ∧ v ∈ T ∨ v=x ∧ u ∈ T := by
  simp only [adjacent,added,List.mem_append,List.mem_map,Prod.mk.injEq]
  grind

private theorem added_fan (x : Nat) (T : Labels) (G : Graph.Edges) :
    neighbours x (added G x T)=T++neighbours x G := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    change neighbours x ((x,a)::added G x T)=_
    simp [neighbours,ih]

private theorem added_simple (loop : Loopless G)
    (simple : ∀ v, (neighbours v G).Nodup) (free : neighbours x G = [])
    (nd : T.Nodup) (out : x ∉ T) :
    Loopless (added G x T) ∧ ∀ v, (neighbours v (added G x T)).Nodup := by
  induction T with
  | nil => exact ⟨loop,simple⟩
  | cons a T ih =>
    obtain ⟨at',clean⟩ := List.nodup_cons.mp nd
    have xa : x ≠ a := fun eq => out (List.mem_cons.mpr (.inl eq))
    obtain ⟨ok,nodup⟩ := ih clean (fun m => out (.tail _ m))
    have fresh : a ∉ neighbours x (added G x T) := by simp [added_fan,free,at']
    change Loopless ((x,a)::added G x T) ∧ _
    refine ⟨?_,?_⟩
    · intro u v uv
      rcases List.mem_cons.mp uv with eq | m
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact xa
      exact ok _ _ m
    intro v
    change (neighbours v ((x,a)::added G x T)).Nodup
    rw [neighbours]
    by_cases vx : v=x
    · subst v
      rw [if_pos rfl]
      exact List.nodup_cons.mpr ⟨fresh,nodup _⟩
    rw [if_neg vx]
    by_cases va : v=a
    · subst v
      rw [if_pos rfl]
      exact List.nodup_cons.mpr ⟨fun m => fresh (adj_symm m),nodup _⟩
    rw [if_neg va]
    exact nodup _

private theorem added_degree (G : Graph.Edges) (T : Labels) (out : x ∉ M)
    (um : u ∈ M) : degree (added G x T) M u = degree G M u := by
  have ux : u ≠ x := fun eq => out (eq ▸ um)
  induction T with
  | nil => rfl
  | cons a T ih =>
    change degree ((x,a)::added G x T) M u = _
    unfold degree at *
    simp only [neighbours,if_neg ux]
    split <;> simp [out,ih]

private theorem added_count (loop : Loopless (added G x T))
    (simple : ∀ v, (neighbours v (added G x T)).Nodup)
    (free : neighbours x G = []) (out : x ∉ M)
    (nd : M.Nodup) (sub : T ⊆ M) :
    incidences (added G x T) (x::M) (x::M) =
      total M (degree G M)+2*T.length := by
  have sep := separate simple (A:=[x]) (B:=M) (X:=x::M) (List.Perm.refl _)
    (List.nodup_cons.mpr ⟨out,nd⟩)
  have zero := max_internal loop simple [x]
  simp only [List.length_cons,List.length_nil] at zero
  have cross : incidences (added G x T) [x] M=T.length := by
    have eq : T.filter (fun y => decide (y ∈ M))=T :=
      List.filter_eq_self.mpr (fun _ m => decide_eq_true (sub m))
    simp [incidences,total,degree,added_fan,free,eq]
  have same : incidences (added G x T) M M = total M (degree G M) := by
    unfold incidences total
    rw [List.map_congr_left (fun _ m => added_degree G T out m)]
  omega

private theorem added_support (bound : Support G M 2) (one : Support G U 1) (x : Nat) :
    Support (added G x (minus M U)) (x::M) 2 := by
  intro Y nd sub ind
  have orig : Independent G Y :=
    fun _ m _ a h => ind _ m _ a (added_edge.mpr (.inl h))
  by_cases hit : x ∈ Y
  · have su : Y.erase x ⊆ U := by
      intro v vm
      obtain ⟨vx,vy⟩ := nd.mem_erase_iff.mp vm
      have m := (List.mem_cons.mp (sub vy)).resolve_left vx
      exact Classical.byContradiction (fun vu => ind _ hit _ vy (added_edge.mpr
        (.inr (.inl ⟨rfl,mem_minus.mpr ⟨m,vu⟩⟩))))
    have := one _ (nd.erase _) su (orig.subset List.erase_subset)
    rw [List.length_erase_of_mem hit] at this
    omega
  exact bound _ nd (fun v m => (List.mem_cons.mp (sub m)).resolve_left
    (fun eq => hit (eq ▸ m))) orig

private theorem two_parts (loop : Loopless K)
    (simple : ∀ v, (neighbours v K).Nodup) (nd : M.Nodup) (bound : Support K M 2)
    (size : M.length=q+2)
    (few : incidences K M M ≤ 2*S (q+2) 2 + 2*(q/2-1)) (hq : 2 ≤ q) :
    ∃ I J : Labels, (I++J).Perm M ∧ Complete K I ∧ Complete K J := by
  let p := q/2+1
  have eq := S_interval (d:=q+2) (m:=2) (q:=p) (by decide)
    (by unfold p; omega) (by unfold p; omega)
  rw [Nat.mul_assoc 2 p,Nat.mul_assoc 2 (q+2)] at eq
  have close : slack K M 2 p+2 < 2*p := by
    unfold slack
    rw [size]
    have : p=q/2+1 := rfl
    omega
  obtain ⟨C,t⟩ := stable loop simple nd bound close
  have length := t.count
  match C with
  | [] => contradiction
  | [_] => simp at length
  | [I,J] => exact ⟨I,J,by simpa using t.perm,t.cliques _ (.head _),t.cliques _ (.tail _ (.head _))⟩
  | _::_::_::_ => simp only [List.length_cons] at length; omega

private theorem strip (free : neighbours x G = []) (out : x ∉ M)
    (perm : (I++J).Perm (x::M))
    (left : Complete (added G x (minus M U)) I)
    (right : Complete (added G x (minus M U)) J)
    (hit : x ∈ I) :
    ∃ A B : Labels, (A++B).Perm M ∧ Complete G A ∧ Complete G B ∧ A ⊆ minus M U := by
  have arrange := ((List.perm_cons_erase hit).append_right J).symm.trans perm
  have part : (I.erase x++J).Perm M := List.Perm.cons_inv arrange
  have avoid {V : Labels} (inc : V ⊆ M) (full : Complete (added G x (minus M U)) V) :
      Complete G V := by
    intro u a v b ne
    have ux : u ≠ x := fun eq => out (eq ▸ inc a)
    have vx : v ≠ x := fun eq => out (eq ▸ inc b)
    exact (added_edge.mp (full _ a _ b ne)).resolve_right
      (fun e => e.elim (fun p => ux p.1) (fun p => vx p.1))
  have si := (List.subset_append_left _ _).trans part.subset
  have sj := (List.subset_append_right _ _).trans part.subset
  refine ⟨I.erase x,J,part,avoid si
    (fun _ a _ b ne => left _ (List.erase_subset a) _ (List.erase_subset b) ne),
    avoid sj right,?_⟩
  intro v vm
  have vx : v ≠ x := fun eq => out (eq ▸ si vm)
  have e := left x hit v (List.erase_subset vm) (Ne.symm vx)
  simpa [added_fan,free] using e

theorem complete_tri (loop : Loopless G) (simple : ∀ v, (neighbours v G).Nodup)
    (nd : I.Nodup) (all : Complete G I) :
    incidences G I I = 2*Group.tri I.length := by
  have lo : I.length*I.length ≤ incidences G I I+I.length :=
    Turan.total_lower (fun u m => full_bound nd (List.Subset.refl I) all (u:=u) m)
  have hi := max_internal loop simple I
  rw [Group.tri_twice]
  cases e : I.length with
  | zero => rw [e] at lo hi; omega
  | succ n =>
    rw [e] at lo hi
    simp only [Nat.succ_sub_one,Nat.mul_succ] at *
    omega

theorem augmented (hq : 2 ≤ q) (loop : Graph.Loopless G)
    (simple : ∀ v, (Graph.neighbours v G).Nodup) (nd : M.Nodup)
    (_sub : U ⊆ M) (bound : Near.Support G M 2) (one : Near.Support G U 1)
    (size : M.length=q+1)
    (few : Graph.total M (Graph.degree G M)+2*(minus M U).length ≤
      2*S (q+2) 2 + 2*(q/2-1)) :
    ∃ I J : Labels, (I++J).Perm M ∧ Near.Complete G I ∧ Near.Complete G J ∧
      I ⊆ minus M U ∧ 2*Group.tri (I.length+1)+2*Group.tri J.length+
      2*Stability.incidences G I J+2*(minus J U).length =
      Graph.total M (Graph.degree G M)+2*(minus M U).length := by
  obtain ⟨x,out,free⟩ := new_label G M
  let T := minus M U
  have sub : T ⊆ M := (List.filter_sublist ..).subset
  obtain ⟨ok,clean⟩ := added_simple (T:=T) loop simple free
    (List.Pairwise.filter _ nd) (fun h => out (sub h))
  have eq := added_count ok clean free out nd sub
  obtain ⟨A,B,perm,left,right⟩ := two_parts ok clean (List.nodup_cons.mpr ⟨out,nd⟩)
    (added_support bound one x) (by simp [size]) (by rw [eq]; exact few) hq
  have split : ∃ I J : Labels, (I++J).Perm M ∧ Complete G I ∧ Complete G J ∧ I ⊆ T := by
    rcases List.mem_append.mp (perm.symm.subset (.head _)) with a | b
    · exact strip free out perm left right a
    exact strip free out (List.perm_append_comm.trans perm) right left b
  obtain ⟨I,J,part,c,d,mark⟩ := split
  refine ⟨I,J,part,c,d,mark,?_⟩
  obtain ⟨ni,nj,_⟩ := nodup_split (part.symm.nodup nd)
  have sep := separate simple part nd
  rw [complete_tri loop simple ni c,complete_tri loop simple nj d] at sep
  have am : minus I U=I := List.filter_eq_self.mpr
    (fun i m => by simp [(mem_minus.mp (mark m)).2])
  have cnt := (part.filter (fun u => !decide (u ∈ U))).length_eq
  rw [List.filter_append,List.length_append] at cnt
  change (minus I U).length+(minus J U).length=(minus M U).length at cnt
  rw [am] at cnt
  have tri : Group.tri (I.length+1)=Group.tri I.length+I.length := rfl
  change _ = incidences G M M+_
  omega

#print axioms augmented

end HHW.ExactPairs.Rainbow.Terminal
