import Budget.Equal
import Synchronization

/-!
# A finite affine bound for short adaptive OR trees

For n ≤ 4d+2 a tree of height h ≤ n−2 satisfies 2n+8d ≤ 5h+8.
This improves the population requirement in the critical-budget lower bound.

The argument is by induction on the population. The finite computation
uses no imported affine estimate and is checked by kernel reduction.
-/

namespace HHW.Budget.Equal.Affine

def mass (n d : Nat) : Nat := ((Synchronization.levels d).map (Lower.binom n)).sum

/-- Strong induction hypothesis on populations strictly below N. -/
def Prior (N : Nat) : Prop :=
  ∀ {n d h b}, n < N → d < n → h+2 ≤ n → n ≤ 4*d+2 →
    Solvable b n d h → 2*n+8*d ≤ 5*h+8

section Support

open Lower (avoid Valid Touch)
open Marked (effective sizes)
open Synchronization (levels)

variable {a b c d h k m n : Nat} {U V p q r X : List Nat} {R S : List (List Nat)}

structure Marks (U : List Nat) (R : List (List Nat)) : Prop extends Family U R where
  three : ∀ p ∈ R, p.length = 3

theorem Marks.tail (w : Marks U (p::R)) : Marks U R :=
  ⟨w.toFamily.tail,fun l hl => w.three l (.tail _ hl)⟩

theorem Marks.front (w : Marks U R) (hp : p ∈ R) : Marks U (p::R.erase p) :=
  ⟨w.toFamily.front hp,fun l hl => w.three l ((List.perm_cons_erase hp).symm.subset hl)⟩

theorem Marks.miss (w : Marks U R) (free : ¬ Touch q R.flatten) :
    Marks (avoid U q) R := ⟨w.toFamily.negative free,w.three⟩

theorem Marks.count (w : Marks U R) : R.flatten.length = 3*R.length := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,ih w.tail,w.three p List.mem_cons_self]
    omega

private theorem additive (U D : List Nat) (R : List (List Nat)) (q : List Nat) :
    Synchronization.total U D R = Synchronization.total (avoid U q) D R +
      Synchronization.total U D (q::R) := by
  induction D with
  | nil => rfl
  | cons k D ih =>
    unfold Synchronization.total at ih ⊢
    simp only [List.map_cons,List.sum_cons]
    rw [Lower.count_split U k R q,ih]
    omega

/-- The parity mass under disjoint positive constraints of given sizes. -/
def packets (n d : Nat) : List Nat → Nat
  | [] => mass n d
  | k::ks => packets n d ks - packets (n-k) d ks

def triples (n d m : Nat) := packets n d (List.replicate m 3)

def residual (R : List (List Nat)) (q : List Nat) := R.map (fun p => (avoid p q).length)

theorem residual_size (R : List (List Nat)) (q : List Nat) :
    (residual R q).sum = (avoid R.flatten q).length := by
  induction R with
  | nil => rfl
  | cons p R ih =>
    simp only [residual,List.map_cons,List.sum_cons,List.flatten_cons,avoid,
        List.filter_append,List.length_append] at ih ⊢
    rw [ih]

private theorem outside (w : Marks U (p::R)) :
    Marks (avoid U p) R := w.tail.miss (w.toFamily.clear (List.Subset.refl _))

private theorem avoid_swap (U p q : List Nat) :
    avoid (avoid U p) q = avoid (avoid U q) p := by
  simp only [avoid,List.filter_filter]
  congr 1
  funext x
  rw [Bool.and_comm]

private theorem avoid_two (nd : U.Nodup) (np : p.Nodup) (sub : p ⊆ U) :
    (avoid (avoid U q) p).length + (avoid p q).length = (avoid U q).length := by
  have h := sizes (avoid U q) p
  have a : (effective (avoid U q) p).Perm (avoid p q) := by
    apply (List.perm_ext_iff_of_nodup
      ((nd.sublist (List.filter_sublist ..)).sublist (List.filter_sublist ..))
      (np.sublist (List.filter_sublist ..))).mpr
    intro i
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩
  rwa [a.length_eq] at h

theorem partial_mass (w : Marks U R) (q : List Nat) (d : Nat) :
    Synchronization.total (avoid U q) (levels d) R =
      packets (avoid U q).length d (residual R q) := by
  induction R generalizing U with
  | nil =>
    have each (k : Nat) : Lower.count (avoid U q) k [] = Lower.binom (avoid U q).length k := rfl
    simp [Synchronization.total,mass,packets,residual,each]
  | cons p R ih =>
    have sum := additive (avoid U q) (levels d) R p
    have len := avoid_two (q:=q) w.unique w.toFamily.head
      (w.toFamily.items List.mem_cons_self)
    rw [ih w.tail,avoid_swap U q p,ih (outside w),avoid_swap U p q] at sum
    change _ = packets _ d ((avoid p q).length::residual R q)
    rw [packets,show (avoid U q).length - (avoid p q).length =
      (avoid (avoid U q) p).length by omega]
    omega

theorem full_mass (w : Marks U R) (d : Nat) :
    Synchronization.total U (levels d) R = triples U.length d R.length := by
  have blank (V : List Nat) : avoid V [] = V := by
    apply List.filter_eq_self.mpr
    simp
  have eq : residual R [] = List.replicate R.length 3 := by
    induction R with
    | nil => rfl
    | cons p R ih =>
      change (avoid p []).length :: residual R [] = _
      rw [List.length_cons,List.replicate_succ,ih w.tail]
      rw [blank,w.three p List.mem_cons_self]
  simpa [eq,blank,triples] using partial_mass w [] d

theorem force (w : Marks U R) (dn : d < U.length) (sub : p ⊆ q)
    (yes : Tree b h (fun X => Valid U d R X ∧ Touch q X)) :
    triples U.length d R.length ≤ packets (avoid U p).length d (residual R p) + 2^h := by
  have pos : Solve b h U d (p::R) := by
    apply yes.mono
    intro X hx
    obtain ⟨i,ix,ip⟩ := headValid hx
    exact ⟨tailValid hx,i,ix,sub ip⟩
  have cap := Synchronization.parity_count_le w.unique dn (Tree.forget pos)
  have sum := additive U (levels d) R p
  rw [full_mass w,partial_mass w] at sum
  omega

/-- A state is hard independently of the names of the items. -/
def Hard (n d m h : Nat) : Prop :=
  ∀ {U R b}, Marks U R → U.length = n → R.length = m → Solve b h U d R → False

theorem by_count (dn : d < n) (bad : 2^h < triples n d m) : Hard n d m h := by
  intro U R b w un rm t
  have cap := Synchronization.parity_count_le w.unique (by omega) (Tree.forget t)
  rw [full_mass w,un,rm] at cap
  omega

theorem by_induction {N : Nat} (prior : Prior N) (lt : n < N) (dn : d < n) (short : h+2 ≤ n) (small : n ≤ 4*d+2)
    (bad : 5*h+8 < 2*n+8*d) : Hard n d 0 h := by
  intro U R b w un rm t
  have e := List.length_eq_zero_iff.mp rm
  subst R
  have full := (full_iff w.unique).mp t
  have := prior (by omega) (by omega) (by omega) (by omega) full
  omega

theorem larger (hard : Hard n d m h) (space : 3*m ≤ n)
    (w : Marks U R) (enough : n ≤ U.length) (rm : R.length = m) (s : Solve b h U d R) : False := by
  have len := w.count
  obtain ⟨r,nd,sub,rl,free⟩ := w.toFamily.free_set (k := n-3*m) (by omega)
  have nv : (R.flatten ++ r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨w.apart,nd,?_⟩
    rintro i ir j jr rfl
    exact free ⟨i,ir,jr⟩
  have sv : R.flatten ++ r ⊆ U := by
    intro i hi
    exact (List.mem_append.mp hi).elim (fun z => w.sub z) (fun z => sub z)
  exact hard ⟨w.toFamily.restrict nv (List.subset_append_left ..),w.three⟩
    (by rw [List.length_append]; omega) rm (remap sv s)


end Support

section Mixed

open Lower (avoid Valid Touch)
open Marked (effective sizes)

variable {a b c d h k m n : Nat} {U V p q r X : List Nat} {R S : List (List Nat)}

private theorem pair_step (w : Family U (p::R)) (two : p.length = 2)
    (s : Solve b (h+1) U (d+1) (p::R)) :
    ∃ V, Family V R ∧ V.length+1 = U.length ∧ Solve b h V d R := by
  obtain ⟨a,c,rfl⟩ : ∃ a c, p=[a,c] := by
    match p with
    | [] => simp at two
    | [_] => simp at two
    | a::c::p' =>
      have eq := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at two; omega : p'.length=0)
      exact ⟨a,c,by rw [eq]⟩
  have ha : a ∈ U := w.items List.mem_cons_self List.mem_cons_self
  have hc : c ∈ U := w.items List.mem_cons_self (.tail _ List.mem_cons_self)
  have ne : a ≠ c := by
    rintro rfl
    exact (List.nodup_cons.mp w.head).1 List.mem_cons_self
  have fc := w.fresh (a := c) (.tail _ List.mem_cons_self)
  have fresh : ∀ X, Valid (U.erase a) d R X → a ∉ X :=
    fun _ hx mem => w.unique.not_mem_erase (hx.2.1 mem)
  have left : ∀ X, Valid (U.erase a) d R X → Valid U (d+1) ([a,c]::R) (a::X) :=
    fun X hx => Lower.Pair.cons_valid hx (fresh X hx) List.erase_subset ha List.mem_cons_self
  refine ⟨U.erase a,w.erase_front List.mem_cons_self,
    (List.perm_cons_erase ha).length_eq.symm,?_⟩
  apply Contract.compress ne s (fun _ hx => hx.1) fresh
    (Lower.Pair.valid_closed (fun q hq mem => fc (List.mem_flatten.mpr ⟨q,hq,mem⟩))) left
  intro X hx
  by_cases cx : c ∈ X
  · simp only [Lower.Pair.turn,if_pos cx]
    exact left X hx
  · simp only [Lower.Pair.turn,if_neg cx]
    exact Lower.Pair.cons_valid hx cx List.erase_subset hc (.tail _ List.mem_cons_self)

/-- All surviving mark lengths after a restriction. -/
def profiles : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range 4).flatMap (fun i => (profiles k).map (i::·))

private theorem in_profiles (w : Marks U R) (q : List Nat) :
    residual R q ∈ profiles R.length := by
  induction R with
  | nil => exact List.mem_cons_self
  | cons p R ih =>
    rw [List.length_cons,profiles]
    have len := w.three p List.mem_cons_self
    have l := sizes p q
    apply List.mem_flatMap.mpr
    exact ⟨(avoid p q).length,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨_,ih w.tail,rfl⟩⟩

/-- A positive answer on two marked labels, or on three labels with
    at least one marked, exceeds capacity for these profiles. -/
def safeMixed (n d m h : Nat) : Bool :=
  (profiles m).all (fun mask =>
    (decide (mask.sum+2 ≠ 3*m) ||
       decide (packets (n-2) d mask + 2^h < triples n d m)) &&
    (decide (3*m ≤ mask.sum) ||
       decide (packets (n-3) d mask + 2^h < triples n d m)))

private theorem blocked (w : Marks U R) (dn : d < U.length)
    (check : safeMixed U.length d R.length h)
    (np : p.Nodup) (su : p ⊆ U) (sq : p ⊆ q)
    (kind : (p.length = 2 ∧ p ⊆ R.flatten) ∨ (p.length = 3 ∧ Touch p R.flatten))
    (yes : Tree b h (fun X => Valid U d R X ∧ Touch q X)) : False := by
  have bad := force w dn sq yes
  have av := avoid_len w.unique np su
  have e := List.all_eq_true.mp check (residual R p) (in_profiles w p)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,residual_size] at e
  have cnt := w.count
  rcases kind with ⟨two,sub⟩|⟨three,hit⟩
  · have ht := avoid_len w.apart np sub
    rw [show (avoid U p).length = U.length-2 by omega] at bad
    omega
  · obtain ⟨i,ir,ip⟩ := hit
    have m : i ∈ effective R.flatten p := List.mem_filter.mpr ⟨ir,decide_eq_true ip⟩
    have ne := List.length_pos_iff.mpr (List.ne_nil_of_mem m)
    have ht := sizes R.flatten p
    rw [show (avoid U p).length = U.length-3 by omega] at bad
    omega

private theorem erase_mark (w : Marks U R) (ax : a ∈ R.flatten)
    (cy : c ∈ U) (cf : c ∉ R.flatten) (sub : q ⊆ [a,c])
    (no : Tree b (h+1) (fun X => Valid U (d+1) R X ∧ ¬ Touch q X))
    (hard : Hard (U.length-3) d (R.length-1) h) : False := by
  obtain ⟨p,hp,ap⟩ := List.mem_flatten.mp ax
  have front := w.front hp
  have au := w.toFamily.items hp ap
  have ac : a ≠ c := by
    rintro rfl
    exact cf (List.mem_flatten.mpr ⟨_,hp,ap⟩)
  have subU : [a,c] ⊆ U := by simp [au,cy]
  have av := avoid_len w.unique (by simp [ac] : [a,c].Nodup) subU
  have rp : (p.erase a).length = 2 := by
    rw [List.length_erase_of_mem ap,w.three p hp]
  have short := front.toFamily.shorter (List.erase_sublist (a:=a) (l:=p)) (by omega)
  have cl : ¬ Touch [a,c] (p.erase a::R.erase p).flatten := by
    rintro ⟨i,ir,iq⟩
    rw [List.flatten_cons] at ir
    rcases List.mem_append.mp ir with ip|irest
    · rcases List.mem_cons.mp iq with e|ic
      · exact front.toFamily.head.not_mem_erase (e ▸ ip)
      · have eq := List.mem_singleton.mp ic
        exact cf (List.mem_flatten.mpr ⟨p,hp,eq ▸ List.erase_subset ip⟩)
    · rcases List.mem_cons.mp iq with e|ic
      · exact front.toFamily.fresh ap (e ▸ irest)
      · have eq := List.mem_singleton.mp ic
        obtain ⟨l,hl,il⟩ := List.mem_flatten.mp irest
        exact cf (List.mem_flatten.mpr ⟨l,List.erase_subset hl,eq ▸ il⟩)
  have ss : Solve b (h+1) (avoid U [a,c]) (d+1) (p.erase a::R.erase p) := by
    apply no.mono
    intro X hx
    have use : Valid U (d+1) R X := by
      apply subValid hx (List.filter_sublist ..).subset
      intro l hl
      rcases List.mem_cons.mp ((List.perm_cons_erase hp).subset hl) with rfl|old
      · exact ⟨_,List.mem_cons_self,List.erase_subset⟩
      · exact ⟨l,.tail _ old,List.Subset.refl _⟩
    refine ⟨use,?_⟩
    rintro ⟨i,ix,iq⟩
    exact of_decide_eq_true (List.mem_filter.mp (hx.2.1 ix)).2 (sub iq)
  obtain ⟨V,fv,vlen,sol⟩ := pair_step (short.negative cl) rp ss
  simp only [List.length_cons,List.length_nil] at av
  have marked : Marks V (R.erase p) := ⟨fv,front.tail.three⟩
  exact hard marked (by omega) (List.length_erase_of_mem hp) sol


theorem mixed (w : Marks U R) (dn : d+1 < U.length) (space : 3*R.length+1 ≤ U.length)
    (check : safeMixed U.length (d+1) R.length (h+1))
    (hard : Hard (U.length-3) d (R.length-1) h)
    (nq : q.Nodup) (sq : q ⊆ U) (hit : Touch q R.flatten)
    (no : Tree b (h+1) (fun X => Valid U (d+1) R X ∧ ¬ Touch q X))
    (yes : Tree b (h+1) (fun X => Valid U (d+1) R X ∧ Touch q X)) : False := by
  obtain ⟨a,ar,aq⟩ := hit
  have eq := List.perm_cons_erase aq
  have nd := eq.nodup nq
  by_cases other : Touch (q.erase a) R.flatten
  · obtain ⟨c,cr,cq⟩ := other
    have ac : a ≠ c := fun e => nq.not_mem_erase (e.symm ▸ cq)
    have pair : [a,c] ⊆ q := by simp [aq,show c ∈ q from List.erase_subset cq]
    exact blocked w dn check (by simp [ac] : [a,c].Nodup) (pair.trans sq) pair
      (.inl ⟨rfl,by simp [ar,cr]⟩) yes
  by_cases big : 2 ≤ (q.erase a).length
  · let p := a::(q.erase a).take 2
    have sp : p.Sublist (a::q.erase a) := .cons_cons _ (List.take_sublist ..)
    have pq := sp.subset.trans eq.symm.subset
    exact blocked w dn check (nd.sublist sp) (pq.trans sq) pq
      (.inr ⟨by simp [p,Nat.min_eq_left big],a,ar,List.mem_cons_self⟩) yes
  by_cases empty : q.erase a = []
  · obtain ⟨p,_,sp,lp,free⟩ := w.toFamily.free_set (k:=1) (by rw [w.count]; omega)
    obtain ⟨c,cp⟩ := List.exists_mem_of_ne_nil p (by rintro rfl; simp at lp)
    have sub : q ⊆ [a,c] := by rw [empty] at eq; exact eq.subset.trans (by simp)
    exact erase_mark w ar (sp cp) (fun cr => free ⟨c,cr,cp⟩) sub no hard
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ empty
  have pat : q.erase a = [c] := by
    have len : (q.erase a).length = 1 := by
      have := List.length_pos_iff.mpr empty
      omega
    generalize q.erase a = p at len hc ⊢
    cases p with
    | nil => simp at len
    | cons z p =>
      simp only [List.length_cons] at len
      have nil := List.length_eq_zero_iff.mp (by omega : p.length=0)
      subst p
      rw [List.mem_singleton] at hc
      rw [hc]
  have sub : q ⊆ [a,c] := by rw [pat] at eq; exact eq.subset
  exact erase_mark w ar (sq (List.erase_subset hc)) (fun cr => other ⟨c,cr,hc⟩) sub no hard


end Mixed

section Split

open Lower (avoid Valid Touch)
open Marked (effective sizes)

variable {a b c d h k m n : Nat} {U V p q r X : List Nat} {R S : List (List Nat)}

private theorem fresh (w : Marks U R) (dn : d < U.length)
    (space : 3*R.length+4 ≤ U.length)
    (short : Hard (U.length-2) d R.length h)
    (long : Hard U.length d (R.length+1) h ∨
      (Hard (U.length-3) d R.length h ∧
        triples (U.length-4) d R.length + 2^h < triples U.length d R.length))
    (nq : q.Nodup) (sq : q ⊆ U) (free : ¬ Touch q R.flatten)
    (no : Tree b h (fun X => Valid U d R X ∧ ¬ Touch q X))
    (yes : Tree b h (fun X => Valid U d R X ∧ Touch q X)) : False := by
  have av := avoid_len w.unique nq sq
  by_cases small : q.length ≤ 2
  · exact larger short (by omega) (w.miss free) (by omega) rfl (miss no)
  have part (k : Nat) : ¬ Touch (q.take k) R.flatten := by
    rintro ⟨i,ir,iq⟩
    exact free ⟨i,ir,(List.take_subset ..) iq⟩
  have limit (k : Nat) (le : k ≤ q.length) :
      (q.take k).length = k := by rw [List.length_take,Nat.min_eq_left le]
  have sub (k : Nat) : q.take k ⊆ U := (List.take_subset ..).trans sq
  have prior (k : Nat) : Solve b h U d (q.take k :: R) := by
    apply yes.mono
    intro X hx
    obtain ⟨i,ix,iq⟩ := headValid hx
    exact ⟨tailValid hx,i,ix,(List.take_subset ..) iq⟩
  rcases long with hard|⟨med,cap⟩
  · have sz := limit 3 (by omega)
    have add : Marks U (q.take 3::R) := by
      refine ⟨w.toFamily.insert (nq.sublist (List.take_sublist ..)) (by omega) (sub 3) (part 3),?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|old
      · exact sz
      · exact w.three p old
    exact hard add rfl rfl (prior 3)
  by_cases middle : q.length = 3
  · exact med (w.miss free) (by omega) rfl (miss no)
  have siz := limit 4 (by omega)
  have sum := force w dn (List.take_subset 4 q) yes
  have nd := nq.sublist (List.take_sublist 4 q)
  have al := avoid_len w.unique nd (sub 4)
  have ew := w.miss (part 4)
  have eq := partial_mass w (q.take 4) d
  rw [full_mass ew,show (avoid U (q.take 4)).length = U.length-4 by omega] at eq
  rw [show (avoid U (q.take 4)).length = U.length-4 by omega,←eq] at sum
  omega

theorem split (hd : 1 ≤ d) (dn : d < n) (space : 3*m+4 ≤ n)
    (check : safeMixed n d m (h+1))
    (old : m=0 ∨ Hard (n-3) (d-1) (m-1) h)
    (short : Hard (n-2) d m (h+1))
    (long : Hard n d (m+1) (h+1) ∨
      (Hard (n-3) d m (h+1) ∧ triples (n-4) d m + 2^(h+1) < triples n d m)) :
    Hard n d m (h+2) := by
  intro U R b w un rm s
  subst n m
  obtain ⟨c,p,_,_,neg,pos⟩ := ask s
  let q := effective U p
  have nq : q.Nodup := w.unique.sublist (List.filter_sublist ..)
  have sq : q ⊆ U := (List.filter_sublist ..).subset
  have no : Tree c (h+1) (fun X => Valid U d R X ∧ ¬ Touch q X) := by
    apply neg.mono
    rintro X ⟨hx,miss⟩
    refine ⟨hx,?_⟩
    rintro ⟨i,ix,ip⟩
    exact miss ⟨i,ix,List.mem_filter.mpr ⟨hx.2.1 ix,decide_eq_true ip⟩⟩
  have yes : Tree c (h+1) (fun X => Valid U d R X ∧ Touch q X) := by
    apply pos.mono
    rintro X ⟨hx,i,ix,iq⟩
    exact ⟨hx,i,ix,effective_sub iq⟩
  by_cases hit : Touch q R.flatten
  · rcases old with empty|hard
    · have eq := List.length_eq_zero_iff.mp empty
      obtain ⟨i,ir,_⟩ := hit
      simp [eq] at ir
    cases d with
    | zero => omega
    | succ d => exact mixed w dn (by omega) check hard nq sq hit no yes
  exact fresh w dn space short long nq sq hit no yes


end Split

section Checking

variable {N n d m h k : Nat}

/-- Initial tests for the recursion. -/
def quick (N n d m h : Nat) : Bool :=
  decide (d<n) &&
  ((decide (n<N) && decide (m=0) && decide (n≤4*d+2) && decide (5*h+8<2*n+8*d) && decide (h+2≤n)) ||
    decide (2^h<triples n d m))

theorem quick_sound (prior : Prior N) (ok : quick N n d m h) : Hard n d m h := by
  simp only [quick,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨dn,⟨⟨⟨⟨lt,e⟩,small⟩,bad⟩,sh⟩|mass⟩
  · subst m
    exact by_induction prior lt dn sh small bad
  · exact by_count dn mass

/-- Every cutoff is one-sided. A false answer carries no conclusion. -/
def check (N : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0,n,d,m,h => quick N n d m h
  | k+1,n,d,m,h => quick N n d m h ||
    (decide (1≤d) && decide (d<n) && decide (2≤h) && decide (m≤3) && decide (3*m+4≤n) &&
      safeMixed n d m (h-1) &&
      (decide (m=0) || check N k (n-3) (d-1) (m-1) (h-2)) &&
      check N k (n-2) d m (h-1) &&
      (check N k n d (m+1) (h-1) ||
        (decide (triples (n-4) d m + 2^(h-1) < triples n d m) &&
         check N k (n-3) d m (h-1))))

theorem check_sound (prior : Prior N) (ok : check N k n d m h) : Hard n d m h := by
  induction k generalizing n d m h with
  | zero => exact quick_sound prior ok
  | succ k ih =>
    rw [check] at ok
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with base|⟨⟨⟨⟨⟨⟨⟨⟨hd,dn⟩,ht⟩,_⟩,room⟩,safe⟩,old⟩,small⟩,large⟩
    · exact quick_sound prior base
    rw [show h=h-2+2 by omega]
    apply split hd dn room
    · rwa [show h-2+1 = h-1 by omega]
    · exact old.imp_right ih
    · rw [show h-2+1 = h-1 by omega]
      exact ih small
    · rw [show h-2+1 = h-1 by omega]
      exact large.imp ih (fun a => ⟨ih a.2,a.1⟩)

def trial (i t : Nat) : Bool := check (4*i+t) 8 (4*i+t) i 0 ((16*i+2*t-9)/5)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 16000000 in
theorem verified : ∀ i : Fin 46, ∀ t : Fin 3, trial (i.val+1) t.val = true := by
  decide +kernel

#print axioms verified
#print axioms check_sound


end Checking

section Bounds

open Lower (binom binom_succ)
variable {a b d h j n i r t : Nat} {U : List Nat} {R : List (List Nat)}

private theorem vertical (n d : Nat) :
    (n+1-d)*binom (n+1) d = (n+1)*binom n d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Nat.sub_mul,Profile.binom_product,binom_succ,Nat.mul_add]
    omega

private theorem lift_row (le : a*(n+1-d) ≤ b*(n+1)) :
    a*binom n d ≤ b*binom (n+1) d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  rw [Nat.mul_left_comm (n+1) a, ←vertical, Nat.mul_left_comm (n+1) b,
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ le

private theorem step (hi : 16 ≤ i) :
    (4*65*66*67)*binom (4*i) i ≤ (49*50*51)*binom (4*(i+1)) (i+1) := by
  have p := lift_row (n := 4*i) (d := i) (a := 65) (b := 49) (by omega)
  have q := lift_row (n := 4*i+1) (d := i) (a := 66) (b := 50) (by omega)
  have r := lift_row (n := 4*i+2) (d := i) (a := 67) (b := 51) (by omega)
  have z : 4*binom (4*i+3) i = binom (4*(i+1)) (i+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i)
    rw [show 4*(i+1) = 4*i+3+1 by omega, Profile.binom_product, ← Nat.mul_assoc]
    rw [show 4*i+3+1 = (i+1)*4 by omega]
  rw [show 4*i+1+1 = 4*i+2 by omega] at q
  rw [show 4*i+2+1 = 4*i+3 by omega] at r
  omega

private theorem fifth_step (le : a*d ≤ b*n) (cmp : 2^r*b^5 ≤ a^5) (pos : 1 ≤ b)
    (low : 2^h < 2^9*d^5) : 2^(h+r) < 2^9*n^5 := by
  have pow := Nat.pow_le_pow_left le 5
  rw [Nat.mul_pow,Nat.mul_pow] at pow
  have prod := Nat.le_trans (Nat.mul_le_mul_right (d^5) cmp) pow
  have big := Nat.mul_lt_mul_of_pos_left low (Nat.pow_pos (a:=2) (n:=r) (by decide))
  apply Nat.lt_of_mul_lt_mul_left (a := b^5)
  have bigger := Nat.mul_lt_mul_of_pos_left big (Nat.pow_pos (n:=5) pos)
  rw [Nat.pow_add]
  calc
    b^5 * (2^h * 2^r) = b^5 * (2^r * 2^h) := by rw [Nat.mul_comm (2^h)]
    _ < b^5 * (2^r * (2^9 * d^5)) := bigger
    _ = 2^9 * (2^r*b^5*d^5) := by grind
    _ ≤ 2^9 * (b^5*n^5) := Nat.mul_le_mul_left _ prod
    _ = b^5 * (2^9*n^5) := by rw [Nat.mul_left_comm]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem large_base : 2^(16*47) < 2^9*(binom (4*47) 47)^5 := by decide +kernel

set_option maxRecDepth 6000 in
private theorem fifth_base (hi : 47 ≤ i) :
    2^(16*i) < 2^9*(binom (4*i) i)^5 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i = 47
    · subst i
      exact large_base
    cases i with
    | zero => omega
    | succ i =>
      have smaller := ih i (by omega) (by omega)
      rw [Nat.mul_succ]
      exact fifth_step (step (by omega : 16 ≤ i)) (by decide) (by decide) smaller

theorem fifth_count (hi : 47 ≤ i) (ht : t ≤ 2) :
    2^(16*i+2*t) < 2^9*(binom (4*i+t) i)^5 := by
  induction t with
  | zero => exact fifth_base hi
  | succ t ih =>
    have prev := ih (by omega)
    rw [Nat.mul_succ 2,← Nat.add_assoc, ← Nat.add_assoc (4*i)]
    exact fifth_step (lift_row (n:=4*i+t) (d:=i) (a:=33) (b:=25) (by omega))
      (by decide) (by decide) prev


theorem eight_linear (dn : d < n) (short : h+2 ≤ n) (small : n ≤ 4*d+2)
    (s : Solvable b n d h) : 2*n+8*d ≤ 5*h+8 := by
  induction n using Nat.strongRecOn generalizing d h b with
  | ind n ih =>
    have prior : Prior n := by
      intro v i t a lt dl sh sz u
      exact ih v lt dl sh sz u
    cases d with
    | zero => omega
    | succ d =>
      by_cases less : n < 4*(d+1)
      · obtain ⟨v,rfl⟩ : ∃ v,n=v+1 := ⟨n-1,by omega⟩
        obtain ⟨k,rfl,u⟩ := shortStep dn (by omega) s
        have := prior (by omega) (by omega) (by omega) (by omega) u
        omega
      let t := n-4*(d+1)
      have eq : 4*(d+1)+t = n := by unfold t; omega
      have ht : t ≤ 2 := by unfold t; omega
      apply Nat.le_of_not_gt
      intro bad
      by_cases big : 47 ≤ d+1
      · have cap := Lower.count_le List.nodup_range (Lower.ofSolvable s.forget)
        change binom (List.range n).length (d+1) ≤ 2^h at cap
        rw [List.length_range] at cap
        have cnt := fifth_count big ht
        rw [eq] at cnt
        have exp := Nat.lt_of_lt_of_le cnt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 5))
        rw [←Nat.pow_mul,←Nat.pow_add] at exp
        exact Nat.not_le_of_gt exp (Nat.pow_le_pow_right (by decide) (by omega))
      have cert := verified ⟨d,by omega⟩ ⟨t,by omega⟩
      change check (4*(d+1)+t) 8 (4*(d+1)+t) (d+1) 0 ((16*(d+1)+2*t-9)/5) = true at cert
      rw [eq] at cert
      have empty : Marks (List.range n) [] :=
        ⟨⟨List.nodup_range,by simp,by simp,by simp⟩,by simp⟩
      exact check_sound prior cert empty List.length_range rfl (s.lift (by omega))

theorem eight_plain (dn : d < n) (short : h+2 ≤ n) (small : n ≤ 4*d+2)
    (s : HHW.Solvable n d h) : 2*n+8*d ≤ 5*h+8 :=
  eight_linear dn short small (of_plain s)

/-- The critical projection requires only 2J ≥ d+7. -/
theorem eight_height (hd : 1 ≤ d) (dn : d < n) (short : h+2 ≤ n)
    (score : d+7+4*h ≤ 2*(n+3*d)) (s : Solvable b n d h) : 3*d ≤ h+1 := by
  by_cases big : 4*d ≤ n
  · exact four_height hd big s
  have := eight_linear dn short (by omega) s
  omega

theorem eight_criterion (large : r+7 ≤ 2*j) : Criterion gamma j r := by
  intro d n h hd dr dn short score s
  have ht := eight_height hd dn short (by omega) s
  have pay := gamma_bound hd
  omega

/-- A height lower bound valid from roughly half a square onward.
    The number d may also be one. -/
theorem eight_marked_lower (hd : 1 ≤ d) (fam : Family U R)
    (space : 2*R.flatten.length + d*d+3*d+6 ≤ 2*(U.length + R.length + total gamma d))
    (s : Solve d h U (d+R.length) R) :
    target U.length R.length d R.flatten.length (total gamma d) ≤ h := by
  have wide : 2*R.length+5*d ≤ 2*U.length := by
    have g := total_bound d
    have marks : 2*R.length ≤ R.flatten.length :=
      (show Family R.flatten R from ⟨fam.apart,fam.apart,List.Subset.refl _,fam.size⟩).card
    by_cases large : 3 ≤ d
    · have := Nat.mul_le_mul_left d large
      omega
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl <;> omega
  by_cases enough : 2*(U.length+R.length)+5*d ≤ 4*h+6
  · rw [target_le]
    have le := Nat.mul_le_mul_left (d+1) enough
    have a : 2*d*(U.length+R.length+3*d+1)+2*(U.length+R.length)+6*(d+1) =
        (d+1)*(2*(U.length+R.length)+5*d)+d*d+3*d+6 := by grind
    have b : (d+1)*(4*h+6) = 2*(2*(d+1)*h) + 6*(d+1) := by grind
    rw [Nat.mul_assoc 2 d] at a
    omega
  let j := U.length+R.length+3*d-2*h
  have cr : Criterion gamma j d :=
    eight_criterion (r := d) (j := j) (by unfold j; omega)
  have bound := account cr fam (Nat.le_refl _) (.inr (by unfold j; omega)) s
  rw [target_le]
  have a : d*(U.length+R.length+3*d+1) = d*(j+1)+d*(2*h) := by
    rw [← Nat.mul_add]
    exact congrArg (d*·) (by unfold j; omega)
  have b : 2*(d+1)*h = d*(2*h) + 2*h := by grind
  omega

theorem eight_lower (hd : 1 ≤ d) (space : d*d+3*d+6 ≤ 2*(n+total gamma d))
    (s : Solvable d n d h) : target n 0 d 0 (total gamma d) ≤ h := by
  have fam : Family (List.range n) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  simpa using eight_marked_lower hd fam (by simpa using space) s


#print axioms eight_linear
#print axioms eight_plain
#print axioms eight_lower
#print axioms eight_marked_lower

end Bounds



section Extension

variable {n v m w g d h j k : Nat} {U : List Nat} {R : List (List Nat)}

private theorem bounded (L : List Nat) (i : Nat) (mem : i ∈ L) : i ≤ L.sum := by
  induction L with
  | nil => simp at mem
  | cons a L ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl|rest
    · omega
    · have := ih rest
      omega

private theorem enlarge (fam : Family U R) (k : Nat) :
    ∃ V : List Nat, Family V R ∧ U ⊆ V ∧ V.length = U.length+k := by
  induction k with
  | zero => exact ⟨U,fam,List.Subset.refl _,rfl⟩
  | succ k ih =>
    obtain ⟨V,w,sub,eq⟩ := ih
    have fresh : V.sum+1 ∉ V := fun mem => Nat.not_succ_le_self _ (bounded V _ mem)
    refine ⟨(V.sum+1)::V,w.restrict (List.nodup_cons.mpr ⟨fresh,w.unique⟩)
      (fun i mem => List.mem_cons_of_mem _ (w.sub mem)),?_,?_⟩
    · exact fun i mem => List.mem_cons_of_mem _ (sub mem)
    · rw [List.length_cons,eq,Nat.add_assoc]

/-- The ceiling is constant throughout the last three populations
    ending at the constructive threshold when its parity is even. -/
private theorem plateau (le : k ≤ 2)
    (gate : v+k+g = w+2*(d+m)*(d+1)+m*d+3)
    (par : ∃ c : Nat, w+2*d*(d+m)+d*m+3*d+1 = 2*c+g)
    (ok : target v m d w g ≤ h) :
    target (v+k) m d w g ≤ h := by
  obtain ⟨c,p⟩ := par
  rw [target_le] at ok ⊢
  have eq : w+d*(v+k+m+3*d+1)+1 = 2*(d+1)*c+g := by grind
  have split : w+d*(v+k+m+3*d+1) = w+d*(v+m+3*d+1)+d*k := by grind
  have small := Nat.mul_le_mul_left d le
  by_cases high : c ≤ h
  · have := Nat.mul_le_mul_left (2*(d+1)) high
    omega
  have cmp := Nat.mul_le_mul_left (2*(d+1)) (by omega : h+1 ≤ c)
  rw [Nat.mul_add,Nat.mul_one] at cmp
  omega

theorem extend_upper (fam : Family U R) (lo : ∀ p ∈ R, 4 ≤ p.length)
    (gate : R.flatten.length+2*(d+R.length)*(d+1)+R.length*d+1 ≤ U.length+total gamma d)
    (par : ∃ c : Nat, R.flatten.length+2*d*(d+R.length)+d*R.length+3*d+1 =
        2*c+total gamma d)
    (ok : target U.length R.length d R.flatten.length (total gamma d) ≤ h) :
    Solve d h U (d+R.length) R := by
  by_cases room : R.flatten.length+2*(d+R.length)*(d+1)+R.length*d+3 ≤ U.length+total gamma d
  · exact (marked_iff fam lo (fun _ => room)).mpr ok
  let k := R.flatten.length+2*(d+R.length)*(d+1)+R.length*d+3-(U.length+total gamma d)
  have eq : U.length+k+total gamma d =
      R.flatten.length+2*(d+R.length)*(d+1)+R.length*d+3 := by unfold k; omega
  obtain ⟨V,w,sub,size⟩ := enlarge fam k
  apply remap sub
  apply (marked_iff w lo (by intro _; omega)).mpr
  rw [size]
  exact plateau (by unfold k; omega) eq par ok

theorem extend_marked_iff (hd : 1 ≤ d) (fam : Family U R) (lo : ∀ p ∈ R, 4 ≤ p.length)
    (gate : R.flatten.length+2*(d+R.length)*(d+1)+R.length*d+1 ≤ U.length+total gamma d)
    (par : ∃ c : Nat, R.flatten.length+2*d*(d+R.length)+d*R.length+3*d+1 =
        2*c+total gamma d) :
    Solve d h U (d+R.length) R ↔ target U.length R.length d R.flatten.length (total gamma d) ≤ h := by
  refine ⟨eight_marked_lower hd fam ?_,extend_upper fam lo gate par⟩
  have ss := Nat.mul_le_mul_left d hd
  have len : 2*(d+R.length)*(d+1) =
      2*(d*d)+2*d+2*(R.length*d)+2*R.length := by grind
  omega

theorem extend_iff (hd : 1 ≤ d) (gate : 2*d*d+2*d+1 ≤ n+total gamma d)
    (par : (d+1)%2 = (total gamma d)%2) :
    Solvable d n d h ↔ target n 0 d 0 (total gamma d) ≤ h := by
  have fam : Family (List.range n) [] := ⟨List.nodup_range,by simp,by simp,by simp⟩
  have len : 2*d*(d+1) = 2*d*d+2*d := by grind
  have g := total_bound d
  have eq : 2*d*d = 2*(d*d) := by grind
  have p : ∃ c : Nat, 2*d*d+3*d+1 = 2*c+total gamma d := by
    refine ⟨(2*d*d+3*d+1-total gamma d)/2,?_⟩
    omega
  simpa [Solvable] using extend_marked_iff (d := d) (h := h) hd fam (by simp)
    (by simpa [len] using gate) (by simpa using p)

#print axioms extend_marked_iff
#print axioms extend_iff
end Extension
end HHW.Budget.Equal.Affine
