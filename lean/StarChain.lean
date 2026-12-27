import Star

/-!
# Chains of star deletions and partitions

Write D for the deleted labels, V for the surviving labels and d for
the final number of defectives. An exchange chain is allowed arbitrary
intermediate systems of positive pools. Its last layer is unrestricted.

If 0 < d ≤ |V|, a chain exists exactly when there is a partition of D ++ V
into blocks represented by the elements of V, such that every original
positive pool of size at most |V| - d has two labels in the same block.
-/

namespace HHW.Star

open Lower

variable {a b i j d h k : Nat} {D U V W X Y Z T p : List Nat}
  {F S : List (List Nat)} {c : Nat → Nat}

/-- A chain deletes the heads of D in order. Each step is witnessed
by precisely the two realization hypotheses used in compress. -/
inductive Chain (V : List Nat) (d : Nat) : List Nat → List (List Nat) → Prop where
  | nil {F : List (List Nat)}
      (full : ∀ X, Valid V d [] X → Valid V d F X) : Chain V d [] F
  | step {a : Nat} {D T : List Nat} {F S : List (List Nat)}
      (rest : Chain V d D S) (sub : T ⊆ D ++ V)
      (left : ∀ X, Valid (D ++ V) (d + D.length) S X →
        Valid (a :: D ++ V) (d + (a :: D).length) F (a :: X))
      (alts : Alternatives T (Valid (D ++ V) (d + D.length) S)
        (Valid (a :: D ++ V) (d + (a :: D).length) F)) :
      Chain V d (a :: D) F

/-- One test of budget per deleted label, with natural subtraction. -/
theorem Chain.compress (chain : Chain V d D F) (nd : (D ++ V).Nodup)
    (tree : Solve h (D ++ V) (d + D.length) F) :
    Solve (h - D.length) V d [] := by
  induction chain generalizing h with
  | nil full => exact tree.mono full
  | @step a D T F S _ sub left alts ih =>
    obtain ⟨aw,nw⟩ := List.nodup_cons.mp nd
    have out : a ∉ T := fun m => aw (sub m)
    have fresh : ∀ X, Valid (D ++ V) (d + D.length) S X → a ∉ X :=
      fun _ hx m => aw (hx.2.1 m)
    have small := Star.compress tree out (fun _ hx => hx.1) fresh alts left
    have solved := ih nw small
    rw [show h - (a :: D).length = h - 1 - D.length by simp; omega]
    exact solved

/-- Every surviving label belongs to a candidate at a positive,
unrestricted defective count. -/
private theorem unrestricted_support (nv : V.Nodup) (hd : 0 < d) (fit : d ≤ V.length)
    (bv : b ∈ V) : ∃ X, Valid V d [] X ∧ b ∈ X := by
  let X := (V.erase b).take (d-1)
  have len : d-1 ≤ (V.erase b).length := by rw [List.length_erase_of_mem bv]; omega
  have sub : X ⊆ V.erase b := List.take_subset _ _
  have nx : X.Nodup := (nv.erase b).sublist (List.take_sublist _ _)
  have bx : b ∉ X := fun m => nv.not_mem_erase (sub m)
  refine ⟨b :: X,⟨List.nodup_cons.mpr ⟨bx,nx⟩,
    List.cons_subset.mpr ⟨bv,sub.trans List.erase_subset⟩,?_,by simp⟩,List.mem_cons_self⟩
  simp [X,List.length_take_of_le len]
  omega

theorem Chain.full_support (chain : Chain V d D F) (nd : (D ++ V).Nodup)
    (hd : 0 < d) (fit : d ≤ V.length) (bu : b ∈ D ++ V) :
    ∃ X, Valid (D ++ V) (d + D.length) F X ∧ b ∈ X := by
  induction chain generalizing b with
  | nil full =>
    obtain ⟨X,hx,bx⟩ := unrestricted_support nd hd fit bu
    exact ⟨X,full X hx,bx⟩
  | @step a D T F S _ _ left _ ih =>
    have nw := (List.nodup_cons.mp nd).2
    rcases List.mem_cons.mp bu with eq | bw
    · have nonempty : V ≠ [] := by intro he; simp [he] at fit; omega
      obtain ⟨X,hx,_⟩ := ih nw (List.mem_append_right D (List.head_mem nonempty))
      exact ⟨a :: X,left X hx,List.mem_cons.mpr (.inl eq)⟩
    · obtain ⟨X,hx,bx⟩ := ih nw bw
      exact ⟨a :: X,left X hx,.tail _ bx⟩

/-- The partition map sends every label to its representative in V.
The representatives are fixed, so there are exactly |V| blocks. -/
def Represents (U V : List Nat) (c : Nat → Nat) : Prop :=
  (∀ i ∈ U, c i ∈ V) ∧ (∀ i ∈ V, c i = i)

/-- The good labels occupy different blocks. -/
def Separate (U : List Nat) (c : Nat → Nat) (X : List Nat) : Prop :=
  ∀ i ∈ U, i ∉ X → ∀ j ∈ U, j ∉ X → c i = c j → i = j

def BlockLayer (U : List Nat) (d : Nat) (c : Nat → Nat) (X : List Nat) : Prop :=
  X.Nodup ∧ X ⊆ U ∧ X.length = d ∧ Separate U c X

def SupportsBlocks (U : List Nat) (d : Nat) (F : List (List Nat)) (c : Nat → Nat) : Prop :=
  ∀ X, BlockLayer U d c X → Valid U d F X

private theorem valid_perm (hx : Valid U d F X) (eq : X.Perm Y) : Valid U d F Y := by
  refine ⟨hx.1.perm eq,eq.symm.subset.trans hx.2.1,eq.length_eq.symm.trans hx.2.2.1,?_⟩
  intro p hp
  obtain ⟨i,ix,ip⟩ := hx.2.2.2 p hp
  exact ⟨i,eq.subset ix,ip⟩

/-- A nonempty exchange set supplies a partner. If it is empty, full
support permits any surviving label to serve as the partner. -/
private theorem partner (chain : Chain V d D S) (nw : (D ++ V).Nodup)
    (hd : 0 < d) (fit : d ≤ V.length) (sub : T ⊆ D ++ V)
    (alts : Alternatives T (Valid (D ++ V) (d + D.length) S)
      (Valid (a :: D ++ V) (d + (a :: D).length) F)) :
    ∃ b ∈ D ++ V, ∀ X, Valid (D ++ V) (d + D.length) S X → b ∉ X →
      Valid (a :: D ++ V) (d + (a :: D).length) F (b :: X) := by
  by_cases empty : T = []
  · subst T
    have nv : V ≠ [] := by intro he; simp [he] at fit; omega
    have bw := List.mem_append_right D (List.head_mem nv)
    obtain ⟨Y,hy,by'⟩ := chain.full_support nw hd fit bw
    exact ⟨_,bw,fun X hx bx => alts X Y _ hx hy bx (.inr ⟨by simp,by'⟩)⟩
  have bt := List.head_mem empty
  exact ⟨_,sub bt,fun X hx bx => alts X X _ hx hx bx (.inl bt)⟩

private theorem restrict_block (aw : a ∉ W) (jz : j ∈ Z)
    (absent : j ≠ a → a ∉ Z) (same : c j = c a)
    (hz : BlockLayer (a :: W) (d+1) c Z) :
    BlockLayer W d c (Z.erase j) := by
  have small : Z.erase j ⊆ W := by
    intro i im
    obtain ⟨ij,iz⟩ := hz.1.mem_erase_iff.mp im
    rcases List.mem_cons.mp (hz.2.1 iz) with eq | iw
    · exact False.elim (absent (fun e => ij (eq.trans e.symm)) (eq ▸ iz))
    · exact iw
  refine ⟨hz.1.erase j,small,by rw [List.length_erase_of_mem jz,hz.2.2.1]; rfl,?_⟩
  have outside (i) (iw : i ∈ W) (miss : i ∉ Z.erase j) :
      ∃ k ∈ a :: W, k ∉ Z ∧ c k = c i ∧ (if k = a then j else k) = i := by
    by_cases eq : i = j
    · subst i
      have ja : j ≠ a := fun e => aw (e ▸ iw)
      exact ⟨a,List.mem_cons_self,absent ja,same.symm,by simp⟩
    · have ia : i ≠ a := fun e => aw (e ▸ iw)
      exact ⟨i,.tail _ iw,fun iz => miss (hz.1.mem_erase_iff.mpr ⟨eq,iz⟩),rfl,by simp [ia]⟩
  intro x xw nx y yw ny eq
  obtain ⟨u,uw,nu,cu,ux⟩ := outside x xw nx
  obtain ⟨v,vw,nv,cv,vy⟩ := outside y yw ny
  have uv := hz.2.2.2 u uw nu v vw nv (cu.trans (eq.trans cv.symm))
  exact ux.symm.trans (uv ▸ vy)

private theorem extend_blocks {c' : Nat → Nat} (aw : a ∉ W) (bw : b ∈ W)
    (same : c' a = c' b) (old : ∀ i ∈ W, c' i = c i)
    (base : SupportsBlocks W d S c)
    (left : ∀ X, Valid W d S X → Valid (a :: W) (d+1) F (a :: X))
    (right : ∀ X, Valid W d S X → b ∉ X → Valid (a :: W) (d+1) F (b :: X)) :
    SupportsBlocks (a :: W) (d+1) F c' := by
  intro Z hz
  have lower (j) (jz : j ∈ Z) (absent : j ≠ a → a ∉ Z)
      (eq : c' j = c' a) : Valid W d S (Z.erase j) := by
    obtain ⟨ny,sub,len,sep⟩ := restrict_block aw jz absent eq hz
    exact base _ ⟨ny,sub,len,fun x xw nx y yw ny e =>
      sep x xw nx y yw ny ((old x xw).trans (e.trans (old y yw).symm))⟩
  by_cases az : a ∈ Z
  · exact valid_perm (left _ (lower a az (fun e => False.elim (e rfl)) rfl))
      (List.perm_cons_erase az).symm
  have bz : b ∈ Z := by
    apply Classical.byContradiction
    intro miss
    have eq := hz.2.2.2 a List.mem_cons_self az b (.tail _ bw) miss same
    exact aw (eq ▸ bw)
  exact valid_perm (right _ (lower b bz (fun _ => az) same.symm) hz.1.not_mem_erase)
    (List.perm_cons_erase bz).symm

theorem Chain.blocks (chain : Chain V d D F) (nd : (D ++ V).Nodup)
    (hd : 0 < d) (fit : d ≤ V.length) :
    ∃ c, Represents (D ++ V) V c ∧ SupportsBlocks (D ++ V) (d + D.length) F c := by
  induction chain with
  | nil full =>
    exact ⟨id,⟨fun _ m => m,fun _ _ => rfl⟩,
      fun X hx => full X ⟨hx.1,hx.2.1,hx.2.2.1,by simp⟩⟩
  | @step a D T F S rest sub left alts ih =>
    obtain ⟨aw,nw⟩ := List.nodup_cons.mp nd
    obtain ⟨c,rep,base⟩ := ih nw
    obtain ⟨b,bw,right⟩ := partner rest nw hd fit sub alts
    let u := fun i => if i = a then c b else c i
    have old (i) (iw : i ∈ D ++ V) : u i = c i := by
      have ne : i ≠ a := fun e => aw (e ▸ iw)
      simp [u,ne]
    have same : u a = u b := by rw [old b bw]; simp [u]
    refine ⟨u,⟨?_,?_⟩,extend_blocks aw bw same old base left right⟩
    · intro i im
      rcases List.mem_cons.mp im with rfl | iw
      · exact same ▸ ((old b bw).symm ▸ rep.1 b bw)
      · exact (old i iw).symm ▸ rep.1 i iw
    · intro i iv
      exact (old i (List.mem_append_right D iv)).trans (rep.2 i iv)

/-- Every pair of distinct labels in a common block is required positive. -/
def blockPairs (U : List Nat) (c : Nat → Nat) : List (List Nat) :=
  U.flatMap fun i => (U.filter fun j => decide (i ≠ j ∧ c i = c j)).map fun j => [i,j]

theorem blockPairs_iff : Valid U d (blockPairs U c) X ↔ BlockLayer U d c X := by
  constructor
  · rintro ⟨nx,sub,len,ok⟩
    refine ⟨nx,sub,len,?_⟩
    intro i iu ix j ju jx eq
    by_cases same : i = j
    · exact same
    have mem : [i,j] ∈ blockPairs U c := by
      apply List.mem_flatMap.mpr
      exact ⟨i,iu,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨ju,by simp [same,eq]⟩,rfl⟩⟩
    obtain ⟨k,kx,kp⟩ := ok [i,j] mem
    simp at kp
    exact False.elim (kp.elim (fun e => ix (e ▸ kx)) (fun e => jx (e ▸ kx)))
  · rintro ⟨nx,sub,len,sep⟩
    refine ⟨nx,sub,len,?_⟩
    intro p hp
    obtain ⟨i,iu,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ju,cond⟩ := List.mem_filter.mp mem
    obtain ⟨ne,eq⟩ := of_decide_eq_true cond
    by_cases ix : i ∈ X
    · exact ⟨i,ix,by simp⟩
    by_cases jx : j ∈ X
    · exact ⟨j,jx,by simp⟩
    · exact False.elim (ne (sep i iu ix j ju jx eq))

private theorem insert_block (hx : BlockLayer W d c X)
    (jw : j ∈ a :: W) (jx : j ∉ X)
    (keep : j = a ∨ ∀ i ∈ W, c i = c a → i ∈ j :: X) :
    BlockLayer (a :: W) (d+1) c (j :: X) := by
  refine ⟨List.nodup_cons.mpr ⟨jx,hx.1⟩,
    List.cons_subset.mpr ⟨jw,fun _ m => .tail _ (hx.2.1 m)⟩,by simp [hx.2.2.1],?_⟩
  have separate (i) (iw : i ∈ W) (ia : c i = c a) (ax : a ∉ j :: X) :
      i ∈ j :: X :=
    keep.elim (fun e => False.elim (ax (List.mem_cons.mpr (.inl e.symm))))
      (fun all => all i iw ia)
  intro i im ix k km kx eq
  rcases List.mem_cons.mp im with rfl | iw <;> rcases List.mem_cons.mp km with rfl | kw
  · rfl
  · exact False.elim (kx (separate k kw eq.symm ix))
  · exact False.elim (ix (separate i iw eq kx))
  · exact hx.2.2.2 i iw (fun m => ix (.tail _ m)) k kw (fun m => kx (.tail _ m)) eq

/-- The converse does not require the reduced count to be positive. -/
theorem chain_of_blocks (nd : (D ++ V).Nodup) (rep : Represents (D ++ V) V c)
    (base : SupportsBlocks (D ++ V) (d + D.length) F c) : Chain V d D F := by
  induction D generalizing F with
  | nil =>
    apply Chain.nil
    intro X hx
    apply base X
    refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
    intro i iv _ j jv _ eq
    exact (rep.2 i iv).symm.trans (eq.trans (rep.2 j jv))
  | cons a D ih =>
    obtain ⟨aw,nw⟩ := List.nodup_cons.mp nd
    let W := D ++ V
    let T := W.filter fun i => decide (c i = c a)
    have mem (i) : i ∈ T ↔ i ∈ W ∧ c i = c a := by simp [T]
    have sub : T ⊆ W := fun i it => ((mem i).mp it).1
    have prior := ih (F := blockPairs W c) nw
      ⟨fun i iw => rep.1 i (.tail _ iw),rep.2⟩ (fun _ hx => blockPairs_iff.mpr hx)
    refine Chain.step prior sub ?_ ?_
    · intro X hx
      exact base _ (insert_block (blockPairs_iff.mp hx) List.mem_cons_self
        (fun m => aw (hx.2.1 m)) (.inl rfl))
    · intro X Y j hx hy jx allowed
      have layer := blockPairs_iff.mp hx
      have jw : j ∈ W := allowed.elim (fun jt => sub jt) (fun h => hy.2.1 h.2)
      apply base
      apply insert_block layer (.tail _ jw) jx
      right
      intro i iw ia
      rcases allowed with jt | ⟨done,_⟩
      · by_cases ix : i ∈ X
        · exact .tail _ ix
        have eq := layer.2.2.2 i iw ix j jw jx (ia.trans ((mem j).mp jt).2.symm)
        exact List.mem_cons.mpr (.inl eq)
      · exact .tail _ (done ((mem i).mpr ⟨iw,ia⟩))

theorem chain_iff_blocks (nd : (D ++ V).Nodup) (hd : 0 < d) (fit : d ≤ V.length) :
    Chain V d D F ↔
    ∃ c, Represents (D ++ V) V c ∧ SupportsBlocks (D ++ V) (d + D.length) F c :=
  ⟨fun chain => chain.blocks nd hd fit,fun ⟨_,rep,base⟩ => chain_of_blocks nd rep base⟩

/-- A repeated block in a pool. -/
def Repeated (c : Nat → Nat) (p : List Nat) : Prop :=
  ∃ i ∈ p, ∃ j ∈ p, i ≠ j ∧ c i = c j

/-- Exactly the nonautomatic pools are required to repeat a block. -/
def MeetsBlocks (g : Nat) (F : List (List Nat)) (c : Nat → Nat) : Prop :=
  ∀ p ∈ F, p.length ≤ g → Repeated c p

private theorem extend_good (nv : V.Nodup) (rep : Represents (D ++ V) V c)
    (np : p.Nodup) (pu : p ⊆ D ++ V) (free : ¬ Repeated c p)
    (fit : p.length + k ≤ V.length) :
    ∃ G, G.Nodup ∧ p ⊆ G ∧ G ⊆ D ++ V ∧ G.length = p.length + k ∧ ¬ Repeated c G := by
  induction k with
  | zero => exact ⟨p,np,List.Subset.refl _,pu,rfl,free⟩
  | succ k ih =>
    obtain ⟨G,ng,pg,gu,len,unique⟩ := ih (by omega)
    have more : ∃ b ∈ V, b ∉ G.map c := by
      apply Classical.byContradiction
      intro no
      have sub : V ⊆ G.map c :=
        fun b bv => Classical.byContradiction (fun absent => no ⟨b,bv,absent⟩)
      have le := nv.length_le_of_subset sub
      rw [List.length_map] at le
      omega
    obtain ⟨b,bv,new⟩ := more
    have diff (j) (jg : j ∈ G) : c j ≠ c b :=
      fun eq => new (List.mem_map.mpr ⟨j,jg,eq.trans (rep.2 b bv)⟩)
    have bg : b ∉ G := fun m => diff b m rfl
    refine ⟨b :: G,List.nodup_cons.mpr ⟨bg,ng⟩,fun i ip => .tail _ (pg ip),
      List.cons_subset.mpr ⟨List.mem_append_right D bv,gu⟩,by simp [len,Nat.add_assoc],?_⟩
    rintro ⟨i,im,j,jm,ne,eq⟩
    rcases List.mem_cons.mp im with rfl | ig <;> rcases List.mem_cons.mp jm with rfl | jg
    · exact ne rfl
    · exact diff j jg eq.symm
    · exact diff i ig eq
    · exact unique ⟨i,ig,j,jg,ne,eq⟩

private theorem avoid_mem : i ∈ avoid U p ↔ i ∈ U ∧ i ∉ p := by simp [avoid]

private theorem complement_len (nu : U.Nodup) (np : p.Nodup) (pu : p ⊆ U) :
    p.length + (avoid U p).length = U.length := by
  have nd : (p ++ avoid U p).Nodup := List.nodup_append.mpr
    ⟨np,nu.filter _,fun i ip j jm eq => (avoid_mem.mp jm).2 (eq ▸ ip)⟩
  have same : (p ++ avoid U p).Perm U := by
    apply (List.perm_ext_iff_of_nodup nd nu).mpr
    intro i
    rw [List.mem_append]
    constructor
    · exact fun m => m.elim (fun ip => pu ip) (fun h => (avoid_mem.mp h).1)
    · intro iu
      by_cases ip : i ∈ p
      · exact .inl ip
      · exact .inr (avoid_mem.mpr ⟨iu,ip⟩)
  simpa using same.length_eq

theorem blocks_iff_pools (nd : (D ++ V).Nodup) (fit : d ≤ V.length)
    (pools : ∀ p ∈ F, p.Nodup ∧ p ⊆ D ++ V)
    (rep : Represents (D ++ V) V c) :
    SupportsBlocks (D ++ V) (d + D.length) F c ↔ MeetsBlocks (V.length - d) F c := by
  constructor
  · intro base p hp size
    apply Classical.byContradiction
    intro free
    obtain ⟨np,pu⟩ := pools p hp
    have nv := (List.nodup_append.mp nd).2.1
    obtain ⟨G,ng,pg,gu,len,indep⟩ :=
      extend_good (k := V.length - d - p.length) nv rep np pu free (by omega)
    have card := complement_len nd ng gu
    rw [List.length_append] at card
    have layer : BlockLayer (D ++ V) (d + D.length) c (avoid (D ++ V) G) := by
      refine ⟨nd.filter _,fun _ m => (avoid_mem.mp m).1,by omega,?_⟩
      intro i iu ix j ju jx eq
      have ig : i ∈ G :=
        Classical.byContradiction (fun m => ix (avoid_mem.mpr ⟨iu,m⟩))
      have jg : j ∈ G :=
        Classical.byContradiction (fun m => jx (avoid_mem.mpr ⟨ju,m⟩))
      exact Classical.byContradiction (fun ne => indep ⟨i,ig,j,jg,ne,eq⟩)
    obtain ⟨i,ix,ip⟩ := (base _ layer).2.2.2 p hp
    exact (avoid_mem.mp ix).2 (pg ip)
  · intro cover X hx
    refine ⟨hx.1,hx.2.1,hx.2.2.1,?_⟩
    intro p hp
    apply Classical.byContradiction
    intro miss
    obtain ⟨np,pu⟩ := pools p hp
    have size : p.length ≤ V.length - d := by
      have dis : (p ++ X).Nodup := List.nodup_append.mpr
        ⟨np,hx.1,fun i ip j jx eq => miss ⟨j,jx,eq ▸ ip⟩⟩
      have sub : p ++ X ⊆ D ++ V :=
        fun _ m => (List.mem_append.mp m).elim (fun h => pu h) (fun h => hx.2.1 h)
      have le := dis.length_le_of_subset sub
      rw [List.length_append,List.length_append,hx.2.2.1] at le
      omega
    obtain ⟨i,ip,j,jp,ne,eq⟩ := cover p hp size
    exact ne (hx.2.2.2 i (pu ip) (fun m => miss ⟨i,m,ip⟩)
      j (pu jp) (fun m => miss ⟨j,m,jp⟩) eq)

/-- The exact partition criterion for a chain in the prescribed order. -/
theorem chain_iff_partition (nd : (D ++ V).Nodup) (hd : 0 < d) (fit : d ≤ V.length)
    (pools : ∀ p ∈ F, p.Nodup ∧ p ⊆ D ++ V) :
    Chain V d D F ↔
      ∃ c, Represents (D ++ V) V c ∧ MeetsBlocks (V.length - d) F c := by
  rw [chain_iff_blocks nd hd fit]
  constructor
  · rintro ⟨c,rep,base⟩
    exact ⟨c,rep,(blocks_iff_pools nd fit pools rep).mp base⟩
  · rintro ⟨c,rep,cover⟩
    exact ⟨c,rep,(blocks_iff_pools nd fit pools rep).mpr cover⟩

/-- When the final layer is nontrivial, there is no truncation of the
saved budget. This also shows the original height is strictly larger
than the number of deletions. -/
theorem Chain.saves (chain : Chain V d D F) (nd : (D ++ V).Nodup)
    (hd : 0 < d) (lt : d < V.length) (tree : Solve h (D ++ V) (d + D.length) F) :
    ∃ k, 0 < k ∧ h = k + D.length ∧ Solve k V d [] := by
  have solved := chain.compress nd tree
  have pos : 0 < h - D.length := by
    apply Nat.lt_of_not_ge
    intro small
    have zero : h - D.length = 0 := by omega
    rw [zero] at solved
    have nv := (List.nodup_append.mp nd).2.1
    have nonempty : V ≠ [] := by intro eq; simp [eq] at lt
    obtain ⟨X,hx,_⟩ :=
      unrestricted_support nv hd (Nat.le_of_lt lt) (List.head_mem nonempty)
    have sub : V ⊆ X := by
      intro b bv
      obtain ⟨Y,hy,by'⟩ := unrestricted_support nv hd (Nat.le_of_lt lt) bv
      exact (Pair.zero_unique solved hy hx).subset by'
    have le := nv.length_le_of_subset sub
    rw [hx.2.2.1] at le
    omega
  exact ⟨_,pos,by omega,solved⟩

private theorem erase_transfer {P Q : List Nat → Prop}
    (tree : Tree h Q) (ok : ∀ X, P X → X.Nodup ∧ b ∈ X ∧ Q (X.erase b)) :
    Tree h P := by
  induction tree generalizing P with
  | leaf one =>
    apply Tree.leaf
    intro X Y hx hy
    obtain ⟨_,bx,x⟩ := ok X hx
    obtain ⟨_,by',y⟩ := ok Y hy
    exact (List.perm_cons_erase bx).trans
      (((one _ _ x y).cons b).trans (List.perm_cons_erase by').symm)
  | ask q _ _ no yes =>
    have hit (X : List Nat) (nd : X.Nodup) :
        Touch q (X.erase b) ↔ Touch (avoid q [b]) X := by
      constructor
      · rintro ⟨i,im,iq⟩
        obtain ⟨ib,ix⟩ := nd.mem_erase_iff.mp im
        exact ⟨i,ix,avoid_mem.mpr ⟨iq,by simp [ib]⟩⟩
      · rintro ⟨i,ix,im⟩
        obtain ⟨iq,ib⟩ := avoid_mem.mp im
        exact ⟨i,nd.mem_erase_iff.mpr ⟨fun e => ib (List.mem_singleton.mpr e),ix⟩,iq⟩
    refine .ask (avoid q [b]) (no ?_) (yes ?_)
    · intro X hx
      obtain ⟨nx,bx,x⟩ := ok X hx.1
      exact ⟨nx,bx,x,mt (hit X nx).mp hx.2⟩
    · intro X hx
      obtain ⟨nx,bx,x⟩ := ok X hx.1
      exact ⟨nx,bx,x,(hit X nx).mpr hx.2⟩

/-- A matching upper bound for the family given by all within-block
positive pairs. Test the head. If it is good, its representative must
be defective and can be erased in its place. -/
theorem expand_blocks (nd : (D ++ V).Nodup) (rep : Represents (D ++ V) V c)
    (tree : Solve h V d []) :
    Solve (h + D.length) (D ++ V) (d + D.length) (blockPairs (D ++ V) c) := by
  induction D with
  | nil =>
    exact tree.mono (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.1,by simp⟩)
  | cons a D ih =>
    obtain ⟨aw,nw⟩ := List.nodup_cons.mp nd
    have prior := ih nw ⟨fun i iw => rep.1 i (.tail _ iw),rep.2⟩
    have bv := rep.1 a List.mem_cons_self
    have bw := List.mem_append_right D bv
    have same := rep.2 _ bv
    refine Tree.ask [a] ?_ ?_
    · apply erase_transfer (b := c a) prior
      intro X hx
      have ax : a ∉ X := fun m => hx.2 ⟨a,m,List.mem_cons_self⟩
      have layer := blockPairs_iff.mp hx.1
      have bx : c a ∈ X := by
        apply Classical.byContradiction
        intro miss
        have eq := layer.2.2.2 a List.mem_cons_self ax _ (.tail _ bw) miss same.symm
        exact aw (eq ▸ bw)
      exact ⟨hx.1.1,bx,blockPairs_iff.mpr (restrict_block aw bx (fun _ => ax) same layer)⟩
    · apply erase_transfer (b := a) prior
      intro X hx
      obtain ⟨i,ix,ip⟩ := hx.2
      have ax : a ∈ X := List.mem_singleton.mp ip ▸ ix
      exact ⟨hx.1.1,ax,blockPairs_iff.mpr
        (restrict_block aw ax (fun ne => False.elim (ne rfl)) rfl (blockPairs_iff.mp hx.1))⟩

/-- Exact height shift for a partition with at most one good per block. -/
theorem block_tree_iff (nd : (D ++ V).Nodup) (rep : Represents (D ++ V) V c)
    (hd : 0 < d) (lt : d < V.length) :
    Solve h (D ++ V) (d + D.length) (blockPairs (D ++ V) c) ↔
      ∃ k, h = k + D.length ∧ Solve k V d [] := by
  constructor
  · intro tree
    have chain := chain_of_blocks (d := d) nd rep (fun _ hx => blockPairs_iff.mpr hx)
    obtain ⟨k,_,eq,small⟩ := chain.saves nd hd lt tree
    exact ⟨k,eq,small⟩
  · rintro ⟨k,rfl,small⟩
    exact expand_blocks nd rep small

/-- The same height shift is sharp over all positive-pool problems
admitting an exchange chain to the given unrestricted layer. -/
theorem sharp_iff (nd : (D ++ V).Nodup) (hd : 0 < d) (lt : d < V.length) :
    (∃ F, Chain V d D F ∧ Solve h (D ++ V) (d + D.length) F) ↔
      ∃ k, h = k + D.length ∧ Solve k V d [] := by
  constructor
  · rintro ⟨F,chain,tree⟩
    obtain ⟨k,_,eq,small⟩ := chain.saves nd hd lt tree
    exact ⟨k,eq,small⟩
  · rintro ⟨k,rfl,small⟩
    have nv : V ≠ [] := by intro e; simp [e] at lt
    let c := fun i => if i ∈ V then i else V.head nv
    have rep : Represents (D ++ V) V c := by
      refine ⟨?_,fun i iv => by simp [c,iv]⟩
      intro i _
      by_cases iv : i ∈ V
      · simp [c,iv]
      · simp [c,iv]
    exact ⟨blockPairs (D ++ V) c,chain_of_blocks nd rep
      (fun _ hx => blockPairs_iff.mpr hx),expand_blocks nd rep small⟩

#print axioms block_tree_iff
#print axioms sharp_iff

/-- Every nonautomatic pool meets the deletion list. -/
theorem Chain.must_touch (chain : Chain V d D F) (nd : (D ++ V).Nodup)
    (hd : 0 < d) (fit : d ≤ V.length) (pools : ∀ p ∈ F, p.Nodup ∧ p ⊆ D ++ V)
    (hp : p ∈ F) (small : p.length ≤ V.length - d) : Touch p D := by
  obtain ⟨c,rep,ok⟩ := (chain_iff_partition nd hd fit pools).mp chain
  obtain ⟨i,ip,j,jp,ne,eq⟩ := ok p hp small
  rcases List.mem_append.mp ((pools p hp).2 ip) with del | iv
  · exact ⟨i,del,ip⟩
  rcases List.mem_append.mp ((pools p hp).2 jp) with del | jv
  · exact ⟨j,del,jp⟩
  exact False.elim (ne ((rep.2 i iv).symm.trans (eq.trans (rep.2 j jv))))

/- Four overlapping triples on four labels. Two deletions suffice.
An undeleted triple obstructs any single deletion. -/
private def four : List (List Nat) := [[0,1,2],[0,1,3],[0,2,3],[1,2,3]]

example : Chain [2,3,4,5] 1 [0,1] four := by
  apply (chain_iff_partition (by decide) (by decide) (by decide) (by decide)).mpr
  refine ⟨fun i => if i < 2 then i+2 else i,?_,?_⟩
  · unfold Represents
    decide
  · unfold MeetsBlocks Repeated
    decide

example : ¬ Chain [1,2,3,4,5] 2 [0] four := by
  intro chain
  obtain ⟨j,jd,jp⟩ := chain.must_touch (p := [1,2,3])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp at jd
  simp [jd] at jp

/- The positive final count is necessary. At d = 0 a singleton
candidate makes the second realization condition vacuous. -/
example : Chain [1] 0 [0] [[0]] := by
  refine Chain.step (S := []) (T := []) (.nil (fun _ h => h)) (by simp) ?_ ?_
  · intro X hx
    have eq : X = [] := List.length_eq_zero_iff.mp hx.2.2.1
    subst X
    simp [Valid,Touch]
  · intro X Y j _ hy _ allowed
    have eq : Y = [] := List.length_eq_zero_iff.mp hy.2.2.1
    simp [eq] at allowed

example (c : Nat → Nat) : ¬ MeetsBlocks 1 [[0]] c := by
  simp [MeetsBlocks,Repeated]

#print axioms Chain.must_touch

#print axioms chain_iff_partition
#print axioms Chain.saves

#print axioms chain_iff_blocks

#print axioms Chain.compress
#print axioms Chain.blocks

end HHW.Star
