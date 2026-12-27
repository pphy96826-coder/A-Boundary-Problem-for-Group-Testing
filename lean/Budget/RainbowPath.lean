import Budget.RainbowPathBase

/-!
# Extracting two critical graphs from one adaptive tree

Follow positive answers for as long as some (d-1)-cover survives.
At the first query that kills all such covers, both labels belong
to every independent (n-d+1)-set. Taking the positive answer is still
possible after adding one of these labels to a surviving cover.
Continue with all positive answers that remain feasible for d-covers.
Throughout both stages a repeated edge is skipped, even in reverse order.
-/

namespace HHW.ExactPairs.Rainbow

open Graph
open Lower (Touch)
open Shadow (Family pair_hit)

variable {n d h k t a b : Nat} {E G K : Graph.Edges} {P : Labels → Prop}
    {X W : Labels}

private structure Clean (n : Nat) (G : Graph.Edges) : Prop where
  dom : Within (List.range n) G
  loop : Loopless G
  simple : ∀ v, (neighbours v G).Nodup

private theorem Clean.add (c : Clean n G) (ha : a < n) (hb : b < n)
    (ne : a ≠ b) (new : b ∉ neighbours a G) : Clean n ((a,b)::G) := by
  refine ⟨?_,?_,?_⟩
  · intro u v m
    rcases List.mem_cons.mp m with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨List.mem_range.mpr ha,List.mem_range.mpr hb⟩
    · exact c.dom u v old
  · intro u v m
    rcases List.mem_cons.mp m with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ne
    · exact c.loop u v old
  · intro v
    rw [neighbours]
    by_cases va : v = a
    · subst v
      rw [if_pos rfl]
      exact List.nodup_cons.mpr ⟨new,c.simple _⟩
    rw [if_neg va]
    by_cases vb : v = b
    · subst v
      rw [if_pos rfl]
      exact List.nodup_cons.mpr
        ⟨fun m => new (adjacent.mpr (adjacent.mp m).symm),c.simple _⟩
    rw [if_neg vb]
    exact c.simple _

private theorem prepend (f : Family n d G X) (met : Touch [a,b] X) :
    Family n d ((a,b)::G) X := by
  refine ⟨f.1,?_⟩
  intro u v m
  rcases List.mem_cons.mp m with eq | old
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact pair_hit.mp met
  · exact f.2 u v old

private theorem extend_inv (inv : ∀ X, Family n d G X → P X) :
    ∀ X, Family n d ((a,b)::G) X → P X ∧ Touch [a,b] X := by
  intro X f
  exact ⟨inv X ⟨f.1,fun u v m => f.2 _ _ (.tail _ m)⟩,
    pair_hit.mpr (f.2 _ _ (.head _))⟩

private theorem repeat_inv (inv : ∀ X, Family n d G X → P X)
    (old : b ∈ neighbours a G) :
    ∀ X, Family n d G X → P X ∧ Touch [a,b] X := by
  intro X f
  exact ⟨inv _ f,pair_hit.mpr ((adjacent.mp old).elim (f.2 _ _) (fun m => (f.2 _ _ m).symm))⟩

private theorem miss_both (none : ¬ ∃ X, Family n d ((a,b)::G) X)
    (f : Family n d G X) : a ∉ X ∧ b ∉ X := by
  have miss : ¬ (a ∈ X ∨ b ∈ X) := fun hit => none ⟨X,prepend f (pair_hit.mpr hit)⟩
  exact ⟨fun m => miss (.inl m),fun m => miss (.inr m)⟩

/-- Continue to a leaf, preserving the old edges and adding only new
    edges whose positive answer leaves some d-cover. -/
private theorem finish (s : Tree n h P) (c : Clean n G) (live : ∃ X, Family n d G X)
    (inv : ∀ X, Family n d G X → P X) :
    ∃ K, Clean n K ∧ G ⊆ K ∧ K.length ≤ G.length+h ∧
    ∃ X, Family n d K X ∧ ∀ Y, Family n d K Y → X.Perm Y := by
  induction s generalizing G with
  | leaf one =>
    obtain ⟨X,f⟩ := live
    exact ⟨G,c,List.Subset.refl _,by omega,X,f,fun Y g => one _ _ (inv X f) (inv Y g)⟩
  | @ask h P a b ha hb ne _ _ ihNo ihYes =>
    by_cases old : b ∈ neighbours a G
    · obtain ⟨K,clean,sub,len,uniq⟩ := ihYes c live (repeat_inv inv old)
      exact ⟨K,clean,sub,by omega,uniq⟩
    by_cases good : ∃ X, Family n d ((a,b)::G) X
    · obtain ⟨K,clean,sub,len,uniq⟩ :=
        ihYes (c.add ha hb ne old) good (extend_inv inv)
      rw [List.length_cons] at len
      exact ⟨K,clean,fun _ m => sub (.tail _ m),by omega,uniq⟩
    · have next : ∀ X, Family n d G X → P X ∧ ¬ Touch [a,b] X := by
        intro X f
        obtain ⟨ax,bx⟩ := miss_both good f
        exact ⟨inv _ f,fun hit => (pair_hit.mp hit).elim ax bx⟩
      obtain ⟨K,clean,sub,len,uniq⟩ := ihNo c live next
      exact ⟨K,clean,sub,by omega,uniq⟩

/-- A query killing all k-covers is contained in every independent
    set of size n-k. Deleting its first endpoint excludes larger sets. -/
private theorem forced (c : Clean n G) (ha : a < n) (hb : b < n) (lt : k+1 < n)
    (none : ¬ ∃ X, Family n k ((a,b)::G) X) :
    ∀ W : Labels, W.Nodup → W ⊆ List.range n → Independent G W →
      n-(k+1)+1 ≤ W.length → W.length=n-(k+1)+1 ∧ a ∈ W ∧ b ∈ W := by
  have both (Y : Labels) (nd : Y.Nodup) (sub : Y ⊆ List.range n) (ok : Independent G Y)
      (sz : n-k ≤ Y.length) : a ∈ Y ∧ b ∈ Y := by
    let V := Y.take (n-k)
    have sy : V ⊆ Y := List.take_subset ..
    have nv : V.Nodup := nd.sublist (List.take_sublist ..)
    have len : V.length+k=n := by
      unfold V
      rw [List.length_take,Nat.min_eq_left sz]
      omega
    have cover := independent_cover c.dom nv (sy.trans sub) (ok.subset sy) len
    obtain ⟨am,bm⟩ := miss_both none cover
    exact ⟨Classical.byContradiction (fun no =>
        am (mem_minus.mpr ⟨List.mem_range.mpr ha,fun av => no (sy av)⟩)),
      Classical.byContradiction (fun no =>
        bm (mem_minus.mpr ⟨List.mem_range.mpr hb,fun bv => no (sy bv)⟩))⟩
  intro W nd sub ok sz
  have ab := both W nd sub ok (by omega)
  refine ⟨?_,ab⟩
  have small : (W.erase a).length < n-k := by
    apply Nat.lt_of_not_ge
    intro large
    have m := both (W.erase a) (nd.erase a) (List.erase_subset.trans sub)
      (ok.subset List.erase_subset) large
    exact nd.not_mem_erase m.1
  rw [List.length_erase_of_mem ab.1] at small
  omega

private theorem terminal_unique (c : Clean n K) (lt : d < n)
    (uniq : ∃ Z, Family n d K Z ∧ ∀ Y, Family n d K Y → Z.Perm Y) :
    ∀ X, Family n d K X → ∀ W : Labels,
      W.Nodup → W ⊆ List.range n → Independent K W → n-d ≤ W.length →
      W ⊆ minus (List.range n) X := by
  obtain ⟨Z,_,one⟩ := uniq
  intro X f W nd sub ok sz i m
  refine mem_minus.mpr ⟨sub m,?_⟩
  intro ix
  let V := i :: (W.erase i).take (n-d-1)
  have tail : (W.erase i).take (n-d-1) ⊆ W.erase i := List.take_subset ..
  have sw : V ⊆ W := List.cons_subset.mpr ⟨m,tail.trans List.erase_subset⟩
  have nv : V.Nodup := List.nodup_cons.mpr
    ⟨fun hit => nd.not_mem_erase (tail hit),(nd.erase i).sublist (List.take_sublist ..)⟩
  have len : V.length+d=n := by
    unfold V
    rw [List.length_cons,List.length_take,List.length_erase_of_mem m]
    omega
  have alt := independent_cover c.dom nv (sw.trans sub) (ok.subset sw) len
  have eq := (one _ f).symm.trans (one _ alt)
  exact (mem_minus.mp (eq.subset ix)).2 (.head _)

/-- Traverse the first phase with one reserved defective. The height
    parameter t always counts the original budget, including this prefix. -/
private theorem walk (s : Tree n h P) (lt : k+1 < n) (c : Clean n G)
    (live : ∃ X, Family n k G X) (inv : ∀ X, Family n (k+1) G X → P X)
    (budget : G.length+h ≤ t) : Nonempty (Critical n (k+1) t) := by
  induction s generalizing G with
  | @leaf _ P one =>
    obtain ⟨X,f⟩ := live
    have ok : Shadow.Open n [] (Family n k G) P :=
      fun _ v _ hn miss _ => inv _ (extend_cover v hn miss)
    have room : X.length+([] : Labels).length+2 ≤ n := by
      rw [f.1.2.2.1,List.length_nil]
      omega
    exact False.elim (Shadow.not_leaf one f room ok)
  | @ask h P a b ha hb ne no yes _ ihYes =>
    by_cases old : b ∈ neighbours a G
    · exact ihYes c live (repeat_inv inv old) (by omega)
    have next := c.add ha hb ne old
    have yesInv := extend_inv (a := a) (b := b) inv
    by_cases possible : ∃ X, Family n k ((a,b)::G) X
    · apply ihYes next possible yesInv
      rw [List.length_cons]
      omega
    obtain ⟨Z,f⟩ := live
    have miss := (miss_both possible f).1
    have big := extend_cover f ha miss
    have more := prepend (a := a) (b := b) big (pair_hit.mpr (.inl (.head _)))
    obtain ⟨K,clean,sub,len,uniq⟩ := finish yes next ⟨_,more⟩ yesInv
    rw [List.length_cons] at len
    have keep (u v : Nat) (adj : v ∈ neighbours u G) : v ∈ neighbours u K :=
      adjacent.mpr ((adjacent.mp adj).imp
        (fun m => sub (.tail _ m)) (fun m => sub (.tail _ m)))
    have tree : Tree n (h+1) P := .ask a b ha hb ne no yes
    exact ⟨⟨G,K,a,b,h+1,budget,by omega,c.dom,clean.dom,c.loop,clean.loop,c.simple,clean.simple,
      keep,adjacent.mpr (.inl (sub (.head _))),forced c ha hb lt possible,
      tree.mono inv,⟨Z,f⟩,uniq,terminal_unique clean lt uniq⟩⟩

/-- The two graphs, their critical edge, and the continuation tree are
    all extracted from a single given exact-pair decision tree. -/
theorem critical (hd : 1 ≤ d) (lt : d < n) (s : Solvable n d h) :
    Nonempty (Critical n d h) := by
  cases d with
  | zero => omega
  | succ k =>
    have clean : Clean n [] := ⟨by simp [Within],by simp [Loopless],by simp [neighbours]⟩
    have live : ∃ X, Family n k [] X := by
      refine ⟨List.range k,⟨List.nodup_range,?_,List.length_range,by simp⟩,by simp [Cover]⟩
      exact fun _ m => List.mem_range.mpr (Nat.lt_trans (List.mem_range.mp m) (by omega))
    exact walk s lt clean live (fun _ f => f.1) (by simp)

#print axioms critical

end HHW.ExactPairs.Rainbow
