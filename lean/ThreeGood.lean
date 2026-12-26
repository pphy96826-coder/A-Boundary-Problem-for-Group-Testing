import TwoGood
import PairGraph

/-!
# A link criterion with three good items

Fixing one good label leaves a graph of possible pairs of other good
labels. If every link graph has disconnected complement, at least n - 2
tests are needed for n ≥ 4. If every complement has at least three
components, at least n - 1 tests are needed for n ≥ 5.

The proof requires only the first three tests of a putative smaller
tree. A label whose link has a large lower bound obstructs every query
with a constant answer on that link. The only other possible first test
is a pair allowing every third label as a completion.
-/

namespace HHW.ThreeGood
open Lower TwoGood

def rest (A : List Nat) (i : Nat) := A.filter (fun x => x ≠ i)

def bad3 (A : List Nat) (i j k : Nat) := bad (rest A i) j k

private def Frame (A : List Nat) (i : Nat) (X : List Nat) :=
  ∃ j k, X = bad3 A i j k

private def Price (A : List Nat) (P : List Nat → Prop) (i n : Nat) : Prop :=
  ∀ h, Tree h (fun X => P X ∧ Frame A i X) → n ≤ h

private def Yes (P : List Nat → Prop) (a b : Nat) (X : List Nat) :=
  P X ∧ Touch [a,b] X

private def No (P : List Nat → Prop) (a b : Nat) (X : List Nat) :=
  P X ∧ ¬ Touch [a,b] X

private def Fixed (P : List Nat → Prop) (a : Nat) (X : List Nat) := P X ∧ a ∈ X

private def FullPair (A W : List Nat) (P : List Nat → Prop) (a b : Nat) :=
  ∀ z ∈ W, z ≠ a → z ≠ b → P (bad3 A a b z)

/-- In the link of i all pairs across three or more classes can occur. -/
def Rich (A : List Nat) (P : List Nat → Prop) (i : Nat) :=
  ∃ f, ThreeColors (A.erase i) f ∧ Covers (rest A i) (A.erase i) f P

variable {A W X : List Nat} {P Q : List Nat → Prop}
  {i j k a b c d x y z h n : Nat} {f : Nat → Nat}

@[simp] theorem mem_rest : x ∈ rest A i ↔ x ∈ A ∧ x ≠ i := by simp [rest]

@[simp] theorem mem_bad3 : x ∈ bad3 A i j k ↔ (x ∈ A ∧ x ≠ i) ∧ x ≠ j ∧ x ≠ k := by
  simp [bad3]

private theorem swap12 (A : List Nat) (i j k : Nat) : bad3 A i j k = bad3 A j i k := by
  simp only [bad3,bad,rest,List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hi : x = i <;> by_cases hj : x = j <;> simp [hi,hj] <;> grind

private theorem swap23 (A : List Nat) (i j k : Nat) : bad3 A i j k = bad3 A i k j :=
  bad_swap _ _ _

private theorem rotate (A : List Nat) (i j k : Nat) : bad3 A i j k = bad3 A k i j := by
  rw [swap23,swap12]

private theorem pair (a b : Nat) (X : List Nat) : Touch [a,b] X ↔ a ∈ X ∨ b ∈ X := by
  simp [Touch]
  grind

private theorem frame_good (fr : Frame A i X) : i ∉ X := by
  obtain ⟨j,k,rfl⟩ := fr
  simp

private theorem frame_sub (fr : Frame A i X) : X ⊆ A := by
  obtain ⟨j,k,rfl⟩ := fr
  exact fun _ m => (mem_bad3.mp m).1.1

private theorem completion (fr : Frame A i X) (ha : a ∈ A) (hb : b ∈ A)
    (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) (miss : ¬ Touch [a,b] X) :
    X = bad3 A a b i := by
  obtain ⟨j,k,rfl⟩ := fr
  have aout : a ∉ bad3 A i j k := fun m => miss ((pair ..).mpr (.inl m))
  have bout : b ∉ bad3 A i j k := fun m => miss ((pair ..).mpr (.inr m))
  have aa : a = j ∨ a = k := by
    apply Classical.byContradiction
    intro no
    exact aout (mem_bad3.mpr ⟨⟨ha,Ne.symm ia⟩,by omega⟩)
  have bb : b = j ∨ b = k := by
    apply Classical.byContradiction
    intro no
    exact bout (mem_bad3.mpr ⟨⟨hb,Ne.symm ib⟩,by omega⟩)
  rw [rotate A a b i]
  rcases aa with rfl | rfl <;> rcases bb with rfl | rfl <;> first
    | exact False.elim (ab rfl)
    | rfl
    | exact swap23 _ _ _ _

private theorem price3 (nd : A.Nodup) (rich : Rich A P i) : Price A P i (A.length - 2) := by
  obtain ⟨f,three,cov⟩ := rich
  intro h t
  have sub : A.erase i ⊆ rest A i := by
    intro j hj
    exact mem_rest.mpr (nd.mem_erase_iff.mp hj).symm
  have bnd := lower_three t (nd.erase i) sub three
    (fun j hj k hk ne => ⟨cov _ hj _ hk ne,j,k,rfl⟩)
  by_cases hi : i ∈ A
  · rw [List.length_erase_of_mem hi] at bnd
    omega
  · rw [List.erase_of_not_mem hi] at bnd
    omega

/-- A positive pair deletes at most one edge of an untouched link. -/
private theorem Price.cut (old : Price A P i n) (ha : a ∈ A) (hb : b ∈ A)
    (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) :
    Price A (Yes P a b) i (n-1) := by
  intro h t
  have bnd : n ≤ h+1 := by
    apply old
    apply Tree.ask [a,b]
    · apply Tree.leaf
      rintro X Y ⟨⟨_,fx⟩,mx⟩ ⟨⟨_,fy⟩,my⟩
      rw [completion fx ha hb ia ib ab mx,completion fy ha hb ia ib ab my]
    · exact t.mono (fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩)
  omega

private theorem Price.keep (old : Price A P i n) (ok : ∀ X, P X → Frame A i X → Q X) :
    Price A Q i n :=
  fun h t => old h (t.mono fun X hx => ⟨ok X hx.1 hx.2,hx.2⟩)

private theorem Price.miss (old : Price A P i n) (ha : a ∈ A) (hb : b ∈ A)
    (ia : i ≠ a) (ib : i ≠ b) (ab : a ≠ b) (out : ¬ P (bad3 A a b i)) :
    Price A (Yes P a b) i n := by
  apply old.keep
  intro X hx fr
  exact ⟨hx,Classical.byContradiction (fun no => out ((completion fr ha hb ia ib ab no) ▸ hx))⟩

private theorem Price.forces (old : Price A P i n) (t : Tree h Q)
    (ok : ∀ X, P X → Frame A i X → Q X) : n ≤ h :=
  old h (t.mono fun X hx => ok X hx.1 hx.2)

/-- Deleting a label leaves at least two colors in a three-color link. -/
private theorem two_left (nd : W.Nodup) (three : ThreeColors W f) (x : Nat) :
    TwoColors (W.erase x) f := by
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := three
  have neq : i ≠ j := fun e => ij (congrArg f e)
  have neq' : i ≠ k := fun e => ik (congrArg f e)
  have neq'' : j ≠ k := fun e => jk (congrArg f e)
  by_cases ix : i = x
  · exact ⟨j,nd.mem_erase_iff.mpr ⟨by omega,hj⟩,k,nd.mem_erase_iff.mpr ⟨by omega,hk⟩,jk⟩
  by_cases jx : j = x
  · exact ⟨i,nd.mem_erase_iff.mpr ⟨ix,hi⟩,k,nd.mem_erase_iff.mpr ⟨by omega,hk⟩,ik⟩
  exact ⟨i,nd.mem_erase_iff.mpr ⟨ix,hi⟩,j,nd.mem_erase_iff.mpr ⟨jx,hj⟩,ij⟩

private theorem three_left (nd : W.Nodup) (three : ThreeColors W f)
    (hy : y ∈ W) (yx : y ≠ x) (e : f y = f x) :
    ThreeColors (W.erase x) f := by
  let r (z : Nat) := if z = x then y else z
  have mem (z) (hz : z ∈ W) : r z ∈ W.erase x := by
    apply nd.mem_erase_iff.mpr
    by_cases zx : z = x <;> simp [r,zx,yx,hy,hz]
  have keep (z) : f (r z) = f z := by
    by_cases zx : z = x <;> simp [r,zx,e]
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := three
  refine ⟨r i,mem i hi,r j,mem j hj,r k,mem k hk,?_⟩
  simp only [keep]
  exact ⟨ij,ik,jk⟩

private theorem erased_covers (nd : A.Nodup) (xa : x ∈ A) (xi : x ≠ i)
    (cov : Covers (rest A i) (A.erase i) f P) :
    Covers (rest A i) ((A.erase i).erase x) f
      (fun X => Fixed P x X ∧ Frame A i X) := by
  intro j hj k hk ne
  obtain ⟨jx,ji⟩ := (nd.erase i).mem_erase_iff.mp hj
  obtain ⟨kx,ki⟩ := (nd.erase i).mem_erase_iff.mp hk
  exact ⟨⟨cov j ji k ki ne,mem_bad.mpr ⟨mem_rest.mpr ⟨xa,xi⟩,Ne.symm jx,Ne.symm kx⟩⟩,
    j,k,rfl⟩

private theorem price_fixed (nd : A.Nodup) (rich : Rich A P i) (hi : i ∈ A)
    (xa : x ∈ A) (xi : x ≠ i) : Price A (Fixed P x) i (A.length - 4) := by
  obtain ⟨f,three,cov⟩ := rich
  intro h t
  have sub : (A.erase i).erase x ⊆ rest A i := by
    intro j hj
    exact mem_rest.mpr (nd.mem_erase_iff.mp (List.erase_subset hj)).symm
  have bnd := lower_two t ((nd.erase i).erase x) sub (two_left (nd.erase i) three x)
    (erased_covers nd xa xi cov)
  rw [List.length_erase_of_mem (nd.mem_erase_iff.mpr ⟨xi,xa⟩),
    List.length_erase_of_mem hi] at bnd
  omega

/-- If deleting x removes no color, the stronger link bound survives. -/
private theorem price_fixed_nonisolated (nd : A.Nodup) (rich : Rich A P i) (hi : i ∈ A)
    (xa : x ∈ A) (xi : x ≠ i) (ya : y ∈ A) (yi : y ≠ i) (yx : y ≠ x)
    (miss : ¬ P (bad3 A i y x)) : Price A (Fixed P x) i (A.length - 3) := by
  obtain ⟨f,three,cov⟩ := rich
  have hy := nd.mem_erase_iff.mpr ⟨yi,ya⟩
  have hx := nd.mem_erase_iff.mpr ⟨xi,xa⟩
  have e : f y = f x := Classical.byContradiction (fun ne => miss (cov _ hy _ hx ne))
  have strong := three_left (nd.erase i) three hy yx e
  intro h t
  have sub : (A.erase i).erase x ⊆ rest A i := by
    intro j hj
    exact mem_rest.mpr (nd.mem_erase_iff.mp (List.erase_subset hj)).symm
  have bnd := lower_three t ((nd.erase i).erase x) sub strong (erased_covers nd xa xi cov)
  rw [List.length_erase_of_mem hx,List.length_erase_of_mem hi] at bnd
  omega

/-- If every completion of ab from W is possible, the negative branch
    is a search for one good item among |W| - 2 positions. -/
private theorem FullPair.lower (full : FullPair A W P a b) (nd : W.Nodup) (sub : W ⊆ A)
    (ha : a ∈ W) (hb : b ∈ W) (ab : a ≠ b) (t : Tree h (No P a b)) :
    W.length ≤ h + 3 := by
  by_cases enough : W.length ≤ 3
  · omega
  let f := fun j : Nat => if j = b then 0 else 1
  have existsZ : ∃ z ∈ W, z ≠ a ∧ z ≠ b := by
    apply Classical.byContradiction
    intro no
    have inc : W ⊆ [a,b] := by
      intro z hz
      by_cases za : z = a
      · simp [za]
      by_cases zb : z = b
      · simp [zb]
      exact False.elim (no ⟨z,hz,za,zb⟩)
    have small : W.length ≤ 2 := nd.length_le_of_subset inc
    omega
  obtain ⟨z,hz,za,zb⟩ := existsZ
  have two : TwoColors (W.erase a) f :=
    ⟨b,nd.mem_erase_iff.mpr ⟨Ne.symm ab,hb⟩,z,nd.mem_erase_iff.mpr ⟨za,hz⟩,by simp [f,zb]⟩
  have inc : W.erase a ⊆ rest A a := by
    intro i hi
    obtain ⟨ia,iw⟩ := nd.mem_erase_iff.mp hi
    exact mem_rest.mpr ⟨sub iw,ia⟩
  have cov : Covers (rest A a) (W.erase a) f (No P a b) := by
    intro i hi j hj ne
    obtain ⟨ia,iw⟩ := nd.mem_erase_iff.mp hi
    obtain ⟨ja,jw⟩ := nd.mem_erase_iff.mp hj
    change No P a b (bad3 A a i j)
    have good (u) (hu : u ∈ W) (ua : u ≠ a) (ub : u ≠ b) :
        No P a b (bad3 A a b u) := ⟨full u hu ua ub,by simp [pair]⟩
    by_cases ib : i = b
    · subst i
      exact good _ jw ja (fun e => ne (congrArg f e.symm))
    by_cases jb : j = b
    · subst j
      rw [swap23]
      exact good _ iw ia ib
    exact False.elim (ne (by simp [f,ib,jb]))
  have bnd := lower_two t (nd.erase a) inc two cov
  rw [List.length_erase_of_mem ha] at bnd
  omega

/-! ## Root restrictions -/

private theorem pad (t : Tree h P) (le : h ≤ n) : Tree n P := by
  induction t generalizing n with
  | leaf one => exact .leaf one
  | ask q _ _ no yes =>
    cases n with
    | zero => omega
    | succ n => exact .ask q (no (by omega)) (yes (by omega))

private theorem peel (t : Tree (h+1) P) :
    ∃ q, Tree h (fun X => P X ∧ ¬ Touch q X) ∧ Tree h (fun X => P X ∧ Touch q X) := by
  cases t with
  | leaf one =>
    exact ⟨[],.leaf (fun X Y hx hy => one X Y hx.1 hy.1),
      .leaf (fun X Y hx hy => one X Y hx.1 hy.1)⟩
  | ask q no yes => exact ⟨q,no,yes⟩

private theorem fresh (nd : W.Nodup) (large : 4 ≤ W.length) (a b c : Nat) :
    ∃ i ∈ W, i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  apply Classical.byContradiction
  intro miss
  have sub : W ⊆ [a,b,c] := by
    intro i hi
    have e : ¬ (i ≠ a ∧ i ≠ b ∧ i ≠ c) := fun ne => miss ⟨i,hi,ne⟩
    simp
    omega
  have lim : W.length ≤ 3 := nd.length_le_of_subset sub
  omega

private theorem three_hit (fr : Frame A i X) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ia : i ≠ a) (ib : i ≠ b) (ic : i ≠ c) {q : List Nat}
    (aq : a ∈ q) (bq : b ∈ q) (cq : c ∈ q) : Touch q X := by
  by_cases yes : Touch [a,b] X
  · rcases (pair ..).mp yes with ax | bx
    · exact ⟨a,ax,aq⟩
    · exact ⟨b,bx,bq⟩
  rw [completion fr ha hb ia ib ab yes]
  exact ⟨c,mem_bad3.mpr ⟨⟨hc,Ne.symm ac⟩,Ne.symm bc,Ne.symm ic⟩,cq⟩

/-- All labels in W have an expensive link. Queries meeting a label
    outside W are already obstructed by a positive restriction. -/
private theorem must_pair (nd : W.Nodup) (sub : W ⊆ A) (supp : ∀ X, P X → X ⊆ A)
    (pos : 0 < W.length)
    (wide : 4 ≤ W.length ∨ ∃ i, i ∉ W ∧ Price A P i (h+1))
    (strong : ∀ i ∈ W, Price A P i (h+1))
    (guard : ∀ x ∈ A, x ∉ W → ¬ Tree h (Fixed P x))
    (t : Tree (h+1) P) :
    ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ FullPair A W P a b ∧
      Tree h (No P a b) ∧ Tree h (Yes P a b) := by
  obtain ⟨q,no,yes⟩ := peel t
  have inc : ∀ x ∈ q, x ∈ A → x ∈ W := by
    intro x xq xa
    apply Classical.byContradiction
    intro out
    exact guard x xa out (yes.mono fun X hx => ⟨hx.1,x,hx.2,xq⟩)
  let r := W.filter (fun x => x ∈ q)
  have nr : r.Nodup := List.Pairwise.filter _ nd
  have sr : r ⊆ W := fun _ m => (List.mem_filter.mp m).1
  have hit (X) (hx : P X) : Touch r X ↔ Touch q X := by
    constructor
    · rintro ⟨x,ix,xr⟩
      exact ⟨x,ix,of_decide_eq_true (List.mem_filter.mp xr).2⟩
    · rintro ⟨x,ix,xq⟩
      exact ⟨x,ix,List.mem_filter.mpr ⟨inc x xq (supp X hx ix),decide_eq_true xq⟩⟩
  have n : Tree h (fun X => P X ∧ ¬ Touch r X) :=
    no.mono (fun X hx => ⟨hx.1,mt (hit X hx.1).mpr hx.2⟩)
  have y : Tree h (fun X => P X ∧ Touch r X) :=
    yes.mono (fun X hx => ⟨hx.1,(hit X hx.1).mp hx.2⟩)
  clear hit
  match r with
  | [] =>
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil W (List.ne_nil_of_length_pos pos)
    have bnd := (strong i hi).forces n (fun _ hx _ => ⟨hx,by simp [Touch]⟩)
    omega
  | [a] =>
    have bnd := (strong a (sr (by simp))).forces n
      (fun X hx fr => ⟨hx,by simpa [Touch] using frame_good fr⟩)
    omega
  | [a,b] =>
    have ha := sr (a := a) (by simp)
    have hb := sr (a := b) (by simp)
    have ab : a ≠ b := by simpa using nr
    refine ⟨a,ha,b,hb,ab,?_,n,y⟩
    intro i hi ia ib
    apply Classical.byContradiction
    intro miss
    have cost := (strong i hi).miss (sub ha) (sub hb) ia ib ab miss
    have bnd := cost.forces y (fun _ hx _ => hx)
    omega
  | a :: b :: c :: L =>
    have ha := sr (a := a) (by simp)
    have hb := sr (a := b) (by simp)
    have hc := sr (a := c) (by simp)
    obtain ⟨i,price,ia,ib,ic⟩ :
        ∃ i, Price A P i (h+1) ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c := by
      rcases wide with large | ⟨i,out,cost⟩
      · obtain ⟨i,hi,ne⟩ := fresh nd large a b c
        exact ⟨i,strong _ hi,ne⟩
      · exact ⟨i,cost,fun e => out (e.symm ▸ ha),fun e => out (e.symm ▸ hb),
          fun e => out (e.symm ▸ hc)⟩
    simp only [List.nodup_cons,List.mem_cons,not_or] at nr
    have bnd := price.forces y (fun X hx fr => ⟨hx,three_hit fr (sub ha) (sub hb)
      (sub hc) nr.1.1 nr.1.2.1 nr.2.1.1 ia ib ic (by simp) (by simp) (by simp)⟩)
    omega

/-- A one-step bound for three good labels. It also applies when a
    discarded label is known defective on some expensive link. -/
private theorem preliminary (nd : W.Nodup) (sub : W ⊆ A) (supp : ∀ X, P X → X ⊆ A)
    (size : W.length = h+4)
    (strong : ∀ i ∈ W, Price A P i (h+1))
    (guard : ∀ x ∈ A, x ∉ W → ¬ Tree h (Fixed P x)) :
    ¬ Tree (h+1) P := by
  intro t
  obtain ⟨a,ha,b,hb,ab,full,no,_⟩ := must_pair nd sub supp (by omega) (.inl (by omega))
    strong guard t
  have bnd := full.lower nd sub ha hb ab no
  omega

/-! ## The five-label endpoint -/

/- The five-label endpoint. Two missing triples through disjoint
   endpoints would impose two different equalities on a common link
   of size four, leaving at most two colors. -/
private theorem conflict (nd : A.Nodup) (small : A.length = 5) (rich : Rich A P i)
    (hi : i ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (ai : a ≠ i) (bi : b ≠ i) (xi : x ≠ i) (yi : y ≠ i)
    (ab : a ≠ b) (xa : x ≠ a) (ya : y ≠ a) (yb : y ≠ b)
    (missA : ¬ P (bad3 A i x a)) (missB : ¬ P (bad3 A i y b)) : False := by
  obtain ⟨f,three,cov⟩ := rich
  have m1 := nd.mem_erase_iff.mpr ⟨ai,ha⟩
  have m2 := nd.mem_erase_iff.mpr ⟨bi,hb⟩
  have mx := nd.mem_erase_iff.mpr ⟨xi,hx⟩
  have my := nd.mem_erase_iff.mpr ⟨yi,hy⟩
  have eq1 : f x = f a := Classical.byContradiction (fun ne => missA (cov _ mx _ m1 ne))
  have eq2 : f y = f b := Classical.byContradiction (fun ne => missB (cov _ my _ m2 ne))
  have na := (nd.erase i).erase a
  have t1 := three_left (nd.erase i) three mx xa eq1
  have t2 := three_left na t1 ((nd.erase i).mem_erase_iff.mpr ⟨ya,my⟩) yb eq2
  obtain ⟨r,hr,s,hs,t,ht,rs,rt,st⟩ := t2
  have nr : r ≠ s := fun e => rs (congrArg f e)
  have nt : r ≠ t := fun e => rt (congrArg f e)
  have ns : s ≠ t := fun e => st (congrArg f e)
  have nd3 : [r,s,t].Nodup := by simp [nr,nt,ns]
  have le : 3 ≤ (((A.erase i).erase a).erase b).length :=
    nd3.length_le_of_subset (by simp [List.cons_subset,hr,hs,ht])
  rw [List.length_erase_of_mem ((nd.erase i).mem_erase_iff.mpr ⟨Ne.symm ab,m2⟩),
    List.length_erase_of_mem m1,List.length_erase_of_mem hi] at le
  omega

private theorem small_full (nd : A.Nodup) (small : A.length = 5)
    (rich : ∀ i ∈ A, Rich A P i)
    (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
    (sub : W ⊆ A) (len : W.length = 3) (outA : a ∉ W) (outB : b ∉ W) :
    Covers (rest A a) W id P ∨ Covers (rest A b) W id P := by
  by_cases yes : Covers (rest A a) W id P
  · exact .inl yes
  right
  obtain ⟨j,hj,k,hk,jk,mA⟩ :
      ∃ j ∈ W, ∃ k ∈ W, j ≠ k ∧ ¬ P (bad3 A a j k) := by
    apply Classical.byContradiction
    intro full
    exact yes (fun j hj k hk ne => Classical.byContradiction
      (fun miss => full ⟨j,hj,k,hk,ne,miss⟩))
  intro u hu v hv uv
  apply Classical.byContradiction
  intro mB
  change j ≠ k at jk
  change u ≠ v at uv
  change ¬ P (bad3 A a j k) at mA
  change ¬ P (bad3 A b u v) at mB
  have meet : j = u ∨ j = v ∨ k = u ∨ k = v := by
    apply Classical.byContradiction
    intro nope
    have four : [j,k,u,v].Nodup := by simp; omega
    have lim : 4 ≤ W.length :=
      four.length_le_of_subset (by simp [List.cons_subset,hj,hk,hu,hv])
    omega
  have result {i x y : Nat} (hi : i ∈ W) (hx : x ∈ W) (hy : y ∈ W)
      (ix : i ≠ x) (iy : i ≠ y) (p : ¬ P (bad3 A a i x)) (q : ¬ P (bad3 A b i y)) :
      False := by
    apply conflict nd small (rich i (sub hi)) (sub hi) ha hb (sub hx) (sub hy)
      (fun e => outA (e.symm ▸ hi)) (fun e => outB (e.symm ▸ hi)) (Ne.symm ix) (Ne.symm iy)
      ab (fun e => outA (e ▸ hx)) (fun e => outA (e ▸ hy)) (fun e => outB (e ▸ hy))
    · rwa [rotate]
    · rwa [rotate]
  rcases meet with rfl | rfl | rfl | rfl
  · exact result hj hk hv jk uv mA mB
  · rw [swap23] at mB
    exact result hj hk hu jk (Ne.symm uv) mA mB
  · rw [swap23] at mA
    exact result hk hj hv (Ne.symm jk) uv mA mB
  · rw [swap23] at mA mB
    exact result hk hj hu (Ne.symm jk) (Ne.symm uv) mA mB

private theorem small_wide (nd : A.Nodup) (small : A.length = 5)
    (rich : ∀ i ∈ A, Rich A P i)
    (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
    (nw : W.Nodup) (sub : W ⊆ A) (len : W.length = 3)
    (outA : a ∉ W) (outB : b ∉ W) :
    ∃ i, i ∉ W ∧ Price A (Yes P a b) i 2 := by
  have three : ThreeColors W id := by
    match W with
    | [] => simp at len
    | [_] => simp at len
    | [_,_] => simp at len
    | x :: y :: z :: L =>
      simp only [List.nodup_cons,List.mem_cons,not_or] at nw
      exact ⟨x,by simp,y,by simp,z,by simp,nw.1.1,nw.1.2.1,nw.2.1.1⟩
  have aux {i j : Nat} (oi : i ∉ W) (oj : j ∉ W) (ja : j ∈ A) (ji : j ≠ i)
      (covered : Covers (rest A i) W id P) : Price A (Fixed P j) i 2 := by
    intro h t
    have inc : W ⊆ rest A i := fun x hx => mem_rest.mpr ⟨sub hx,fun e => oi (e ▸ hx)⟩
    have bnd := lower_three t nw inc three (fun u hu v hv ne =>
      ⟨⟨covered _ hu _ hv ne,mem_bad.mpr ⟨mem_rest.mpr ⟨ja,ji⟩,
        fun e => oj (e.symm ▸ hu),fun e => oj (e.symm ▸ hv)⟩⟩,u,v,rfl⟩)
    omega
  rcases small_full nd small rich ha hb ab sub len outA outB with full | full
  · exact ⟨a,outA,(aux outA outB hb (Ne.symm ab) full).keep
      (fun X hx _ => ⟨hx.1,(pair ..).mpr (.inr hx.2)⟩)⟩
  · exact ⟨b,outB,(aux outB outA ha ab full).keep
      (fun X hx _ => ⟨hx.1,(pair ..).mpr (.inl hx.2)⟩)⟩

/-! ## Three tests rule out the smaller budget -/

private theorem fixed_not (nd : A.Nodup) (size : A.length = n+5)
    (supp : ∀ X, P X → X ⊆ A) (rich : ∀ i ∈ A, Rich A P i) (xa : x ∈ A) :
    ¬ Tree (n+1) (Fixed P x) := by
  have len : (A.erase x).length = n+4 := by rw [List.length_erase_of_mem xa]; omega
  have strong : ∀ i ∈ A.erase x, Price A (Fixed P x) i (n+1) := by
    intro i hi
    obtain ⟨ix,ia⟩ := nd.mem_erase_iff.mp hi
    have cost := price_fixed nd (rich i ia) ia xa (Ne.symm ix)
    rwa [show A.length - 4 = n+1 by omega] at cost
  apply preliminary (nd.erase x) List.erase_subset (fun X hx => supp X hx.1) len strong
  intro y ya out t
  have eq : y = x := Classical.byContradiction
    (fun ne => out (nd.mem_erase_iff.mpr ⟨ne,ya⟩))
  subst y
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil (A.erase x)
    (List.ne_nil_of_length_pos (by omega))
  have bnd := (strong i hi).forces t (fun _ hx _ => ⟨hx,hx.2⟩)
  omega

private theorem second (nd : A.Nodup) (size : A.length = n+5)
    (supp : ∀ X, P X → X ⊆ A) (rich : ∀ i ∈ A, Rich A P i)
    (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
    (t : Tree (n+2) (Yes P a b)) :
    ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
      (¬ P (bad3 A a c d) ∨ ¬ P (bad3 A b c d)) ∧
      Tree (n+1) (Yes (Yes P a b) c d) := by
  let W := (A.erase a).erase b
  have nw : W.Nodup := (nd.erase a).erase b
  have sub : W ⊆ A := List.erase_subset.trans List.erase_subset
  have eq (i) : i ∈ W ↔ i ≠ b ∧ i ≠ a ∧ i ∈ A := by
    rw [show W = (A.erase a).erase b by rfl,(nd.erase a).mem_erase_iff,nd.mem_erase_iff]
  have len : W.length = n+3 := by
    unfold W
    rw [List.length_erase_of_mem (nd.mem_erase_iff.mpr ⟨Ne.symm ab,hb⟩),
      List.length_erase_of_mem ha]
    omega
  have wide : 4 ≤ W.length ∨ ∃ i, i ∉ W ∧ Price A (Yes P a b) i (n+2) := by
    by_cases big : 4 ≤ W.length
    · exact .inl big
    right
    have zn : n = 0 := by omega
    subst n
    exact small_wide nd (by omega) rich ha hb ab nw sub (by omega)
      (fun m => ((eq _).mp m).2.1 rfl) (fun m => ((eq _).mp m).1 rfl)
  have strong (i) (hi : i ∈ W) : Price A (Yes P a b) i (n+2) := by
    obtain ⟨ib,ia,iu⟩ := (eq i).mp hi
    have cost := (price3 nd (rich i iu)).cut ha hb ia ib ab
    rwa [show A.length - 2 - 1 = n+2 by omega] at cost
  have guard (x) (xa : x ∈ A) (out : x ∉ W) : ¬ Tree (n+1) (Fixed (Yes P a b) x) := by
    intro old
    apply fixed_not nd size supp rich xa
    apply old.mono
    intro X hx
    refine ⟨⟨hx.1,(pair ..).mpr ?_⟩,hx.2⟩
    by_cases xb : x = b
    · exact .inr (xb ▸ hx.2)
    by_cases xx : x = a
    · exact .inl (xx ▸ hx.2)
    exact False.elim (out ((eq x).mpr ⟨xb,xx,xa⟩))
  obtain ⟨c,hc,d,hd,cd,full,no,yes⟩ :=
    must_pair nw sub (fun X hx => supp X hx.1) (by omega) wide strong guard t
  obtain ⟨cb,ca,cu⟩ := (eq c).mp hc
  obtain ⟨db,da,du⟩ := (eq d).mp hd
  refine ⟨c,cu,d,du,cd,ca,cb,da,db,?_,yes⟩
  by_cases acd : P (bad3 A a c d)
  · by_cases bcd : P (bad3 A b c d)
    · have all : FullPair A A (Yes P a b) c d := by
        intro z hz zc zd
        by_cases za : z = a
        · subst z
          rw [rotate]
          exact ⟨acd,(pair ..).mpr (.inr (mem_bad3.mpr
            ⟨⟨hb,Ne.symm ab⟩,Ne.symm cb,Ne.symm db⟩))⟩
        by_cases zb : z = b
        · subst z
          rw [rotate]
          exact ⟨bcd,(pair ..).mpr (.inl (mem_bad3.mpr
            ⟨⟨ha,ab⟩,Ne.symm ca,Ne.symm da⟩))⟩
        exact full z ((eq z).mpr ⟨zb,za,hz⟩) zc zd
      have bnd := all.lower nd (List.Subset.refl _) cu du cd no
      omega
    · exact .inr bcd
  · exact .inl acd

/-- With acd unavailable, all links except possibly b remain expensive
    after both tests ab and cd are positive. -/
private theorem third (nd : A.Nodup) (size : A.length = n+5)
    (supp : ∀ X, P X → X ⊆ A) (rich : ∀ i ∈ A, Rich A P i)
    (ha : a ∈ A) (hb : b ∈ A) (ab : a ≠ b)
    (hc : c ∈ A) (hd : d ∈ A) (cd : c ≠ d)
    (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b)
    (miss : ¬ P (bad3 A a c d)) :
    ¬ Tree (n+1) (Yes (Yes P a b) c d) := by
  let Q := Yes (Yes P a b) c d
  have len : (A.erase b).length = n+4 := by rw [List.length_erase_of_mem hb]; omega
  have strong (i) (hi : i ∈ A.erase b) : Price A Q i (n+1) := by
    obtain ⟨ib,iu⟩ := nd.mem_erase_iff.mp hi
    rw [show n+1 = A.length - 4 by omega]
    by_cases ia : i = a
    · subst i
      have old : Price A (Yes P a b) a (A.length-4) :=
        (price_fixed nd (rich a ha) ha hb (Ne.symm ab)).keep
          (fun _ hx _ => ⟨hx.1,(pair ..).mpr (.inr hx.2)⟩)
      apply old.miss hc hd (Ne.symm ca) (Ne.symm da) cd
      intro h
      exact miss ((rotate A c d a) ▸ h.1)
    by_cases ic : i = c
    · subst i
      have absent : ¬ P (bad3 A c a d) := by rwa [swap12]
      have old := price_fixed_nonisolated nd (rich c hc) hc hd (Ne.symm cd)
        ha (Ne.symm ca) (Ne.symm da) absent
      have next := old.cut ha hb ca cb ab
      rw [show A.length - 3 - 1 = A.length - 4 by omega] at next
      exact next.keep (fun _ hx _ => ⟨⟨hx.1.1,hx.2⟩,(pair ..).mpr (.inr hx.1.2)⟩)
    by_cases id : i = d
    · subst i
      have absent : ¬ P (bad3 A d a c) := by rwa [← rotate A a c d]
      have old := price_fixed_nonisolated nd (rich d hd) hd hc cd ha
        (Ne.symm da) (Ne.symm ca) absent
      have next := old.cut ha hb da db ab
      rw [show A.length - 3 - 1 = A.length - 4 by omega] at next
      exact next.keep (fun _ hx _ => ⟨⟨hx.1.1,hx.2⟩,(pair ..).mpr (.inl hx.1.2)⟩)
    have old := ((price3 nd (rich i iu)).cut ha hb ia ib ab).cut hc hd ic id cd
    rwa [show A.length - 2 - 1 - 1 = A.length - 4 by omega] at old
  apply preliminary (nd.erase b) List.erase_subset
    (fun X hx => supp X hx.1.1) len strong
  intro x xu out t
  have eq : x = b := Classical.byContradiction
    (fun ne => out (nd.mem_erase_iff.mpr ⟨ne,xu⟩))
  subst x
  have bnd := (strong a (nd.mem_erase_iff.mpr ⟨ab,ha⟩)).forces t
    (fun _ hx fr => ⟨hx,((pair ..).mp hx.1.2).resolve_left (frame_good fr)⟩)
  omega

theorem rich_lower (nd : A.Nodup) (large : 5 ≤ A.length)
    (supp : ∀ X, P X → X ⊆ A) (rich : ∀ i ∈ A, Rich A P i)
    (t : Tree h P) : A.length ≤ h+1 := by
  apply Classical.byContradiction
  intro small
  let n := A.length - 5
  have size : A.length = n+5 := by unfold n; omega
  have first (i) (hi : i ∈ A) : Price A P i (n+3) := by
    have old := price3 nd (rich i hi)
    rwa [show A.length - 2 = n+3 by omega] at old
  obtain ⟨a,ha,b,hb,ab,_,_,yes⟩ := must_pair nd (List.Subset.refl _) supp
    (by omega) (.inl (by omega)) first (fun _ hx out => False.elim (out hx))
    (pad t (by omega))
  obtain ⟨c,hc,d,hd,cd,ca,cb,da,db,missing,last⟩ := second nd size supp rich ha hb ab yes
  rcases missing with miss | miss
  · exact third nd size supp rich ha hb ab hc hd cd ca cb da db miss last
  · apply third nd size supp rich hb ha (Ne.symm ab) hc hd cd cb ca db da miss
    exact last.mono (fun X hx => ⟨⟨hx.1.1,(pair ..).mpr ((pair ..).mp hx.1.2).symm⟩,hx.2⟩)

/-! ## Link complements and the original positive-pool model -/

/-- The link at i. Distinct j and k are adjacent when the candidate
    with precisely i,j,k good is in the original family. -/
def link (A : List Nat) (P : List Nat → Prop) (i : Nat) : Graph :=
  fun j k => P (bad3 A i j k)

theorem link_sym (A : List Nat) (P : List Nat → Prop) (i : Nat) :
    Symmetric (link A P i) := by
  intro j k e
  change P (bad3 A i k j)
  rw [swap23]
  exact e

private theorem link_rich (many : Three (A.erase i) (link A P i)) : Rich A P i := by
  classical
  let L := Linked (A.erase i) (link A P i)
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := many
  let f (z : Nat) := if L a z then 0 else if L b z then 1 else 2
  refine ⟨f,⟨a,ha,b,hb,c,hc,?_⟩,?_⟩
  · simp [f,L,ab,ac,bc,Linked.refl]
  · intro x hx y hy diff
    change link A P i x y
    apply Classical.byContradiction
    intro miss
    have p := Linked.step (.refl x) hx hy miss
    have eq (z) : L z x ↔ L z y :=
      ⟨fun q => q.trans p,fun q => q.trans (p.symm (link_sym A P i))⟩
    exact diff (by simp [f,eq])

/-- If each link complement has at least three components, even an
    arbitrary larger family containing the triples requires n - 1 tests. -/
theorem link_lower (nd : A.Nodup) (large : 5 ≤ A.length)
    (many : ∀ i ∈ A, Three (A.erase i) (link A P i))
    (t : Tree h P) : A.length ≤ h + 1 := by
  let Q := fun X => P X ∧ X ⊆ A
  refine rich_lower nd large (fun X (hx : Q X) => hx.2) ?_
    (t.mono (fun _ hx => hx.1))
  intro i hi
  obtain ⟨f,parts,cov⟩ := link_rich (many i hi)
  exact ⟨f,parts,fun j hj k hk ne =>
    ⟨cov j hj k hk ne,frame_sub (i := i) ⟨j,k,rfl⟩⟩⟩

/-- A nontrivial partition of the link complement into components. -/
def Disconnected (A : List Nat) (P : List Nat → Prop) (i : Nat) :=
  ∃ a ∈ A.erase i, ∃ b ∈ A.erase i, ¬ Linked (A.erase i) (link A P i) a b

/-- Disconnected link complements already force n - 2 tests. -/
theorem disconnected_lower (nd : A.Nodup) (large : 4 ≤ A.length)
    (many : ∀ i ∈ A, Disconnected A P i)
    (t : Tree h P) : A.length ≤ h + 2 := by
  classical
  let Q := fun X => P X ∧ X ⊆ A
  let n := A.length - 4
  have size : A.length = n+4 := by unfold n; omega
  have strong (i) (hi : i ∈ A) : Price A Q i (n+1) := by
    intro h t
    let L := Linked (A.erase i) (link A P i)
    obtain ⟨a,ha,b,hb,ab⟩ := many i hi
    let f (z : Nat) := if L a z then 0 else 1
    have two : TwoColors (A.erase i) f := ⟨a,ha,b,hb,by simp [f,L,ab,Linked.refl]⟩
    have sub : A.erase i ⊆ rest A i :=
      fun x m => mem_rest.mpr (nd.mem_erase_iff.mp m).symm
    have cov : Covers (rest A i) (A.erase i) f (fun X => Q X ∧ Frame A i X) := by
      intro x hx y hy diff
      have fr : Frame A i (bad3 A i x y) := ⟨x,y,rfl⟩
      refine ⟨⟨?_,frame_sub fr⟩,fr⟩
      change link A P i x y
      apply Classical.byContradiction
      intro miss
      have p := Linked.step (.refl x) hx hy miss
      have eq : L a x ↔ L a y :=
        ⟨fun q => q.trans p,fun q => q.trans (p.symm (link_sym A P i))⟩
      exact diff (by simp [f,eq])
    have bnd := lower_two t (nd.erase i) sub two cov
    rw [List.length_erase_of_mem hi] at bnd
    omega
  apply Classical.byContradiction
  intro small
  exact preliminary nd (List.Subset.refl _) (fun X hx => hx.2) size strong
    (fun _ hx out => False.elim (out hx)) (pad (t.mono (fun _ hx => hx.1)) (by omega))

/-- Optimality of individual testing for arbitrary positive pools
    satisfying the three-component link criterion. -/
theorem individual_pools {R : List (List Nat)} (nd : A.Nodup) (large : 5 ≤ A.length)
    (many : ∀ i ∈ A, Three (A.erase i) (link A (Valid A (A.length-3) R) i)) :
    Solve (A.length-1) A (A.length-3) R ∧
      ∀ h < A.length-1, ¬ Solve h A (A.length-3) R := by
  constructor
  · have old := (PairGraph.solve_iff nd).mpr (individual A.length (A.length-3))
    exact Tree.mono old (fun X hx => ⟨hx.1,hx.2.1,hx.2.2.1,by simp⟩)
  · intro h small t
    have := link_lower nd large many t
    omega

#print axioms disconnected_lower
#print axioms link_lower
#print axioms individual_pools

end HHW.ThreeGood
