import ThreeGood

/-!
# A deletion criterion for arbitrary families of three good labels

The active set U shrinks along a sequence of singleton tests. The
ambient set A remains fixed, so all candidates are expressed using
their original defective complements. The theorem identifies exactly
when one can save a query relative to n - 1.
-/

namespace HHW.ThreeExact
open Lower TwoGood ThreeGood

variable {A U V W B X Y q : List Nat} {P Q : List Nat → Prop}
  {a b i j k x y z c d n h : Nat} {f g : Nat → Nat}

private theorem mem3 : x ∈ bad3 A i j k ↔ x ∈ A ∧ x ≠ i ∧ x ≠ j ∧ x ≠ k := by
  simp [bad3,rest,and_assoc]

private theorem swap12 (A : List Nat) (i j k : Nat) : bad3 A i j k = bad3 A j i k := by
  simp only [bad3,bad,rest,List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hi : x = i <;> by_cases hj : x = j <;> simp [hi,hj] <;> grind

private theorem swap23 (A : List Nat) (i j k : Nat) : bad3 A i j k = bad3 A i k j :=
  bad_swap _ _ _

private theorem rotate (A : List Nat) (i j k : Nat) : bad3 A i j k = bad3 A k i j := by
  rw [swap23,swap12]

private theorem in_rest (nd : U.Nodup) (sub : U ⊆ A) (x : Nat) : U.erase x ⊆ rest A x := by
  intro i m
  obtain ⟨ix,iu⟩ := nd.mem_erase_iff.mp m
  exact List.mem_filter.mpr ⟨sub iu,decide_eq_true ix⟩

def Inputs (A U : List Nat) (P : List Nat → Prop) (X : List Nat) : Prop :=
  ∃ i ∈ U, ∃ j ∈ U, ∃ k ∈ U, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    P (bad3 A i j k) ∧ X.Perm (bad3 A i j k)

/-- One may delete x precisely when its current link complement has
    at most two components. Terminate on four or fewer labels. -/
inductive Peel (A : List Nat) (P : List Nat → Prop) : List Nat → Prop where
  | stop {U : List Nat} (small : U.length ≤ 4) : Peel A P U
  | erase {U : List Nat} {x : Nat} (hx : x ∈ U) (few : ¬ Three (U.erase x) (link A P x))
      (cont : Peel A P (U.erase x)) : Peel A P U

def TwoParts (A U : List Nat) (P : List Nat → Prop) (x : Nat) :=
  ∃ f, TwoColors (U.erase x) f ∧ Covers (rest A x) (U.erase x) f P

/-- A certificate for the intermediate n - 2 lower bound. -/
inductive Strong2 (A : List Nat) (P : List Nat → Prop) : List Nat → Prop where
  | mk {U : List Nat} (size : 4 ≤ U.length)
      (next : ∀ x ∈ U, ¬ TwoParts A U P x → Strong2 A P (U.erase x)) :
      Strong2 A P U

/-- Only the triples in U are relevant when comparing two predicates. -/
def Includes (A U : List Nat) (P Q : List Nat → Prop) :=
  ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, i ≠ j → i ≠ k → j ≠ k →
    P (bad3 A i j k) → Q (bad3 A i j k)

private theorem Includes.restrict (inc : Includes A U P Q) (sub : V ⊆ U) : Includes A V P Q :=
  fun _ hi _ hj _ hk => inc _ (sub hi) _ (sub hj) _ (sub hk)

private theorem Includes.mono (inc : Includes A U P Q) (x : Nat) (hx : x ∈ U)
    (nd : U.Nodup) (parts : TwoParts A U P x) : TwoParts A U Q x := by
  obtain ⟨f,two,cov⟩ := parts
  refine ⟨f,two,?_⟩
  intro i hi j hj ne
  obtain ⟨ix,iu⟩ := nd.mem_erase_iff.mp hi
  obtain ⟨jx,ju⟩ := nd.mem_erase_iff.mp hj
  exact inc _ hx _ iu _ ju (Ne.symm ix) (Ne.symm jx) (fun e => ne (congrArg f e))
    (cov _ hi _ hj ne)

private theorem Strong2.mono (s : Strong2 A P U) (nd : U.Nodup) (inc : Includes A U P Q) :
    Strong2 A Q U := by
  induction s with
  | mk size next ih =>
    apply Strong2.mk size
    intro x hx few
    exact ih x hx (fun parts => few (inc.mono x hx nd parts)) (nd.erase x)
      (inc.restrict List.erase_subset)

/-! ## Two disjoint cross-class families -/

def Positive (q : List Nat) (P : List Nat → Prop) := fun X => P X ∧ Touch q X

private theorem shrink (nd : U.Nodup) (cov : Covers A U f P)
    (hit : ∃ i ∈ U, ∃ j ∈ U, f i ≠ f j ∧ Touch q (bad A i j)) :
    ∃ W : List Nat, W.Nodup ∧ W ⊆ U ∧ U.length ≤ W.length + 1 ∧
      TwoColors W f ∧ Covers A W f (Positive q P) := by
  obtain ⟨i,hi,j,hj,ne,x,m,xq⟩ := hit
  obtain ⟨xa,xi,xj⟩ := mem_bad.mp m
  refine ⟨U.erase x,nd.erase x,List.erase_subset,?_,
    ⟨i,nd.mem_erase_iff.mpr ⟨Ne.symm xi,hi⟩,j,
      nd.mem_erase_iff.mpr ⟨Ne.symm xj,hj⟩,ne⟩,?_⟩
  · by_cases xu : x ∈ U
    · rw [List.length_erase_of_mem xu]; omega
    · rw [List.erase_of_not_mem xu]; omega
  · intro u hu v hv uv
    obtain ⟨ux,uu⟩ := nd.mem_erase_iff.mp hu
    obtain ⟨vx,vu⟩ := nd.mem_erase_iff.mp hv
    exact ⟨cov u uu v vu uv,x,mem_bad.mpr ⟨xa,Ne.symm ux,Ne.symm vx⟩,xq⟩

/-- The two families need not use the same labels or parts.
    Label a is always good in the first family and bad in the second.
    An informative test admits compatible positive restrictions in both. -/
theorem joint (t : Tree h P)
    (nu : U.Nodup) (su : U ⊆ A) (two : TwoColors U f) (cu : Covers A U f P)
    (nv : V.Nodup) (sv : V ⊆ B) (two' : TwoColors V g) (cv : Covers B V g P)
    (ga : a ∉ A) (ba : a ∈ B) (out : a ∉ V) :
    U.length ≤ h+1 ∨ V.length ≤ h+1 := by
  induction t generalizing U V with
  | leaf one =>
    obtain ⟨i,hi,j,hj,ne⟩ := two
    obtain ⟨x,hx,y,hy,xy⟩ := two'
    have per := one _ _ (cu i hi j hj ne) (cv x hx y hy xy)
    have ma : a ∈ bad B x y := mem_bad.mpr
      ⟨ba,fun e => out (e.symm ▸ hx),fun e => out (e.symm ▸ hy)⟩
    exact False.elim (ga (mem_bad.mp (per.mem_iff.mpr ma)).1)
  | @ask h P q no _ _ yes =>
    by_cases hit : ∃ i ∈ U, ∃ j ∈ U, f i ≠ f j ∧ Touch q (bad A i j)
    · by_cases hit' : ∃ i ∈ V, ∃ j ∈ V, g i ≠ g j ∧ Touch q (bad B i j)
      · obtain ⟨W,nw,sw,bw,tw,cw⟩ := shrink nu cu hit
        obtain ⟨Z,nz,sz,bz,tz,cz⟩ := shrink nv cv hit'
        have low := yes nw (sw.trans su) tw cw nz (sz.trans sv) tz cz (fun az => out (sz az))
        omega
      · exact .inr (lower_two no nv sv two'
          (fun i hi j hj ne => ⟨cv _ hi _ hj ne,fun m => hit' ⟨i,hi,j,hj,ne,m⟩⟩))
    · exact .inl (lower_two no nu su two
        (fun i hi j hj ne => ⟨cu _ hi _ hj ne,fun m => hit ⟨i,hi,j,hj,ne,m⟩⟩))

/-! ## The intermediate bound -/

private def Side (A W : List Nat) (P : List Nat → Prop) (x : Nat) :=
  ∃ f, TwoColors W f ∧ Covers (rest A x) W f P

private def Full (A U : List Nat) (P : List Nat → Prop) (x y : Nat) :=
  ∀ z ∈ U, z ≠ x → z ≠ y → P (bad3 A x y z)

private theorem active (nd : U.Nodup) (sub : U ⊆ A) (u : x ∈ U)
    (xy : x ≠ y) (v : y ∈ U) :
    ((U.erase x).erase y).Nodup ∧ (U.erase x).erase y ⊆ A ∧
    x ∉ (U.erase x).erase y ∧ y ∉ (U.erase x).erase y ∧
    ((U.erase x).erase y).length = U.length - 2 := by
  refine ⟨(nd.erase x).erase y,List.erase_subset.trans (List.erase_subset.trans sub),
    fun m => nd.not_mem_erase (List.erase_subset m),(nd.erase x).not_mem_erase,?_⟩
  rw [List.length_erase_of_mem (nd.mem_erase_iff.mpr ⟨Ne.symm xy,v⟩),
    List.length_erase_of_mem u]
  omega

private theorem keep_two (nd : W.Nodup) (two : TwoColors W f) (zmem : z ∈ W)
    (ne : z ≠ y) (eq : f z = f y) : TwoColors (W.erase y) f := by
  let r (x : Nat) := if x = y then z else x
  have mem (x) (hx : x ∈ W) : r x ∈ W.erase y := by
    apply nd.mem_erase_iff.mpr
    by_cases xy : x = y <;> simp [r,xy,zmem,ne,hx]
  have keep (x) : f (r x) = f x := by
    by_cases xy : x = y <;> simp [r,xy,eq]
  obtain ⟨a,ha,b,hb,ab⟩ := two
  exact ⟨r a,mem _ ha,r b,mem _ hb,by rw [keep,keep]; exact ab⟩

private theorem missing_side (nd : U.Nodup) (parts : TwoParts A U P x)
    (hu : y ∈ U) (yx : y ≠ x) (hz : z ∈ U) (zx : z ≠ x) (zy : z ≠ y)
    (miss : ¬ P (bad3 A x y z)) : Side A ((U.erase x).erase y) P x := by
  obtain ⟨f,two,cov⟩ := parts
  have ym := nd.mem_erase_iff.mpr ⟨yx,hu⟩
  have zm := nd.mem_erase_iff.mpr ⟨zx,hz⟩
  have e : f z = f y := Classical.byContradiction
    (fun ne => miss (cov _ ym _ zm (Ne.symm ne)))
  exact ⟨f,keep_two (nd.erase x) two zm zy e,
    fun i hi j hj => cov _ (List.erase_subset hi) _ (List.erase_subset hj)⟩

private theorem star_side (nd : W.Nodup) (sub : W ⊆ U) (size : 2 ≤ W.length)
    (xw : x ∉ W) (yw : y ∈ W) (full : Full A U P x y) : Side A W P x := by
  let f := fun i : Nat => if i = y then 0 else 1
  obtain ⟨z,zw,zy⟩ : ∃ z ∈ W, z ≠ y := by
    apply Classical.byContradiction
    intro no
    have inc : W ⊆ [y] := fun i m => List.mem_singleton.mpr
      (Classical.byContradiction (fun ne => no ⟨i,m,ne⟩))
    have le : W.length ≤ 1 := nd.length_le_of_subset inc
    omega
  refine ⟨f,⟨y,yw,z,zw,by simp [f,zy]⟩,?_⟩
  intro i hi j hj ne
  change P (bad3 A x i j)
  by_cases iy : i = y
  · subst i
    exact full j (sub hj) (fun e => xw (e ▸ hj)) (fun e => ne (congrArg f e.symm))
  by_cases jy : j = y
  · subst j
    rw [swap23]
    exact full i (sub hi) (fun e => xw (e ▸ hi)) iy
  exact False.elim (ne (by simp [f,iy,jy]))

private theorem joint_side (nw : W.Nodup) (sub : W ⊆ A) (hx : x ∈ A) (hy : y ∈ A)
    (xy : x ≠ y) (xw : x ∉ W) (yw : y ∉ W)
    (xq : x ∈ q) (yq : y ∈ q) (left : Side A W P x) (right : Side A W P y)
    (yes : Tree h (Positive q P)) : W.length ≤ h + 1 := by
  have extend {i j : Nat} (oi : i ∉ W) (oj : j ∉ W) (ja : j ∈ A) (ji : j ≠ i)
      (jq : j ∈ q) (side : Side A W P i) :
      W ⊆ rest A i ∧ Side A W (Positive q P) i := by
    obtain ⟨f,two,cov⟩ := side
    refine ⟨fun z m => List.mem_filter.mpr ⟨sub m,decide_eq_true (fun e => oi (e ▸ m))⟩,
      f,two,?_⟩
    intro a ha b hb ne
    exact ⟨cov _ ha _ hb ne,j,mem3.mpr
      ⟨ja,ji,fun e => oj (e.symm ▸ ha),fun e => oj (e.symm ▸ hb)⟩,jq⟩
  obtain ⟨sw,f,two,lc⟩ := extend xw yw hy (Ne.symm xy) yq left
  obtain ⟨sv,g,two',rc⟩ := extend yw xw hx xy xq right
  have bnd := joint yes nw sw two lc nw sv two' rc
    (by simp [rest] : x ∉ rest A x) (by simp [rest,hx,xy] : x ∈ rest A y) xw
  exact bnd.elim id id

/-- If the positive branch has small budget, every pair in the test
    must allow all completions. -/
private theorem full_of_short (nd : U.Nodup) (sub : U ⊆ A)
    (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y) (xq : x ∈ q) (yq : y ∈ q)
    (tx : TwoParts A U P x) (ty : TwoParts A U P y)
    (yes : Tree h (Positive q P)) (short : h+3 < U.length) : Full A U P x y := by
  intro z hz zx zy
  apply Classical.byContradiction
  intro miss
  obtain ⟨nw,inc,ox,oy,len⟩ := active nd sub hx xy hy
  have left := missing_side nd tx hy (Ne.symm xy) hz zx zy miss
  have right := missing_side nd ty hx xy hz zy zx
    (show ¬ P (bad3 A y x z) by rwa [swap12])
  rw [List.erase_comm y x] at right
  have bnd := joint_side nw inc (sub hx) (sub hy) xy ox oy xq yq left right yes
  omega

private theorem first_two (nd : U.Nodup) (sub : U ⊆ A)
    (inU : ∀ i ∈ q, i ∈ A → i ∈ U)
    (parts : ∀ i ∈ q, i ∈ U → TwoParts A U P i)
    (hx : x ∈ U) (xq : x ∈ q)
    (no : Tree h (fun X => P X ∧ ¬ Touch q X))
    (yes : Tree h (Positive q P)) : U.length ≤ h + 3 := by
  apply Classical.byContradiction
  intro fail
  have short : h+3 < U.length := by omega
  have tx := parts x xq hx
  by_cases plural : ∃ y ∈ q, y ∈ U ∧ x ≠ y
  · obtain ⟨y,yq,hy,xy⟩ := plural
    have ty := parts y yq hy
    have full := full_of_short nd sub hx hy xy xq yq tx ty yes short
    by_cases more : ∃ z ∈ q, z ∈ U ∧ z ≠ x ∧ z ≠ y
    · obtain ⟨z,zq,hz,zx,zy⟩ := more
      have tz := parts z zq hz
      have xz := full_of_short nd sub hx hz (Ne.symm zx) xq zq tx tz yes short
      have yz := full_of_short nd sub hy hz (Ne.symm zy) yq zq ty tz yes short
      obtain ⟨nw,inc,ox,oy,len⟩ := active nd sub hx xy hy
      have zw := (nd.erase x).mem_erase_iff.mpr ⟨zy,nd.mem_erase_iff.mpr ⟨zx,hz⟩⟩
      have si : (U.erase x).erase y ⊆ U := List.erase_subset.trans List.erase_subset
      have bnd := joint_side nw inc (sub hx) (sub hy) xy ox oy xq yq
        (star_side nw si (by omega) ox zw xz) (star_side nw si (by omega) oy zw yz) yes
      omega
    · have len := List.length_erase_of_mem hx
      have complete : Full A U (fun X => P X ∧ ¬ Touch q X) x y := by
        intro z hz zx zy
        refine ⟨full z hz zx zy,?_⟩
        rintro ⟨k,m,kq⟩
        obtain ⟨ka,kx,ky,_⟩ := mem3.mp m
        exact more ⟨k,kq,inU k kq ka,kx,ky⟩
      obtain ⟨f,two,cov⟩ := star_side (nd.erase x) List.erase_subset (by omega)
        nd.not_mem_erase (nd.mem_erase_iff.mpr ⟨Ne.symm xy,hy⟩) complete
      have bnd := lower_two no (nd.erase x) (in_rest nd sub x) two cov
      omega
  · obtain ⟨f,two,cov⟩ := tx
    have bnd : (U.erase x).length ≤ h+2 := by
      apply lower_two no (nd.erase x) (in_rest nd sub x) two
      intro i hi j hj ne
      refine ⟨cov _ hi _ hj ne,?_⟩
      rintro ⟨k,m,kq⟩
      obtain ⟨ka,kx,_⟩ := mem3.mp m
      exact plural ⟨k,kq,inU k kq ka,Ne.symm kx⟩
    rw [List.length_erase_of_mem hx] at bnd
    omega

private theorem Strong2.not_unique (s : Strong2 A P U) (nd : U.Nodup) (sub : U ⊆ A)
    (unique : ∀ X Y, P X → P Y → X.Perm Y) : False := by
  induction s with
  | @mk U size next ih =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil U (List.ne_nil_of_length_pos (by omega))
    by_cases parts : TwoParts A U P x
    · have bnd := first_two (q := [x]) (P := P) (h := 0) nd sub
        (fun i iq _ => List.mem_singleton.mp iq ▸ hx)
        (fun i iq _ => List.mem_singleton.mp iq ▸ parts) hx (by simp)
        (.leaf (fun X Y hx hy => unique X Y hx.1 hy.1))
        (.leaf (fun X Y hx hy => unique X Y hx.1 hy.1))
      omega
    · exact ih _ hx parts (nd.erase x) (List.erase_subset.trans sub)

private theorem remove_inc (nd : U.Nodup) (xa : x ∈ A) (xq : x ∈ q) (P : List Nat → Prop) :
    Includes A (U.erase x) P (Positive q P) := by
  intro i hi j hj k hk _ _ _ m
  exact ⟨m,x,mem3.mpr ⟨xa,Ne.symm (nd.mem_erase_iff.mp hi).1,
    Ne.symm (nd.mem_erase_iff.mp hj).1,Ne.symm (nd.mem_erase_iff.mp hk).1⟩,xq⟩

theorem Strong2.lower (s : Strong2 A P U) (nd : U.Nodup) (sub : U ⊆ A)
    (t : Tree h P) : U.length ≤ h+2 := by
  induction t generalizing U with
  | leaf one => exact False.elim (s.not_unique nd sub one)
  | @ask h P q no yes ihno ihyes =>
    by_cases hit : ∃ x ∈ q, x ∈ A
    · obtain ⟨x,xq,xa⟩ := hit
      by_cases out : ∃ y ∈ q, y ∈ A ∧ y ∉ U
      · obtain ⟨y,yq,ya,yu⟩ := out
        have inc := remove_inc nd ya yq P
        rw [List.erase_of_not_mem yu] at inc
        have bnd := ihyes (s.mono nd inc) nd sub
        omega
      have inU : ∀ i ∈ q, i ∈ A → i ∈ U := fun i iq ia =>
        Classical.byContradiction (fun iu => out ⟨i,iq,ia,iu⟩)
      by_cases weak : ∃ y ∈ q, y ∈ U ∧ ¬ TwoParts A U P y
      · obtain ⟨y,yq,yu,few⟩ := weak
        cases s with
        | mk _ next =>
          have sm := (next y yu few).mono (nd.erase y) (remove_inc nd (sub yu) yq P)
          have bnd := ihyes sm (nd.erase y) (List.erase_subset.trans sub)
          rw [List.length_erase_of_mem yu] at bnd
          omega
      have parts : ∀ i ∈ q, i ∈ U → TwoParts A U P i := fun i iq iu =>
        Classical.byContradiction (fun fail => weak ⟨i,iq,iu,fail⟩)
      exact first_two nd sub inU parts (inU x xq xa) xq no yes
    · have inc : Includes A U P (fun X => P X ∧ ¬ Touch q X) := by
        intro i _ j _ k _ _ _ _ hx
        exact ⟨hx,fun ⟨x,m,xq⟩ => hit ⟨x,xq,(mem3.mp m).1⟩⟩
      have bnd := ihno (s.mono nd inc) nd sub
      omega

/-! ## Stability under deletion and a positive pair -/

private theorem witnesses (many : Three (U.erase i) (link A P i)) :
    ∃ f, ThreeColors (U.erase i) f ∧ Covers (rest A i) (U.erase i) f P := by
  classical
  let L := Linked (U.erase i) (link A P i)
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

private theorem delete_one (nd : U.Nodup) (many : Three (U.erase i) (link A P i)) (x : Nat) :
    TwoParts A (U.erase x) P i := by
  obtain ⟨f,⟨a,ha,b,hb,c,hc,ab,ac,bc⟩,cov⟩ := witnesses many
  unfold TwoParts
  rw [List.erase_comm x i]
  refine ⟨f,?_,fun j hj k hk => cov _ (List.erase_subset hj) _ (List.erase_subset hk)⟩
  have ne : a ≠ b := fun e => ab (congrArg f e)
  have ne' : a ≠ c := fun e => ac (congrArg f e)
  have ne'' : b ≠ c := fun e => bc (congrArg f e)
  have d := nd.erase i
  by_cases ax : a = x
  · exact ⟨b,d.mem_erase_iff.mpr ⟨by omega,hb⟩,c,d.mem_erase_iff.mpr ⟨by omega,hc⟩,bc⟩
  by_cases bx : b = x
  · exact ⟨a,d.mem_erase_iff.mpr ⟨ax,ha⟩,c,d.mem_erase_iff.mpr ⟨by omega,hc⟩,ac⟩
  exact ⟨a,d.mem_erase_iff.mpr ⟨ax,ha⟩,b,d.mem_erase_iff.mpr ⟨bx,hb⟩,ab⟩

/-- A new positive pair merges at most two classes in an outside link. -/
private theorem join_pair (nd : U.Nodup) (sub : U ⊆ A)
    (many : Three (U.erase i) (link A P i))
    (hx : x ∈ U) (hy : y ∈ U) (xy : x ≠ y) (xi : x ≠ i) (yi : y ≠ i) :
    TwoParts A U (Positive [x,y] P) i := by
  obtain ⟨f,⟨a,ha,b,hb,c,hc,ab,ac,bc⟩,cov⟩ := witnesses many
  let r (j : Nat) := if f j = f x ∨ f j = f y then 0 else 1
  have rx : r x = 0 := by simp [r]
  have ry : r y = 0 := by simp [r]
  obtain ⟨z,hz,other⟩ : ∃ z ∈ U.erase i, ¬ (f z = f x ∨ f z = f y) := by
    by_cases e : f a = f x ∨ f a = f y
    · by_cases e' : f b = f x ∨ f b = f y
      · exact ⟨c,hc,by omega⟩
      · exact ⟨b,hb,e'⟩
    · exact ⟨a,ha,e⟩
  refine ⟨r,⟨x,nd.mem_erase_iff.mpr ⟨xi,hx⟩,z,hz,by simp [r,other]⟩,?_⟩
  intro j hj k hk ne
  have diff : f j ≠ f k := fun e => ne (by simp [r,e])
  refine ⟨cov _ hj _ hk diff,?_⟩
  by_cases xx : x = j ∨ x = k
  · by_cases yy : y = j ∨ y = k
    · rcases xx with rfl | rfl <;> rcases yy with rfl | rfl <;> first
        | exact False.elim (xy rfl)
        | exact False.elim (ne (rx.trans ry.symm))
        | exact False.elim (ne (ry.trans rx.symm))
    · exact ⟨y,mem3.mpr ⟨sub hy,yi,by omega⟩,by simp⟩
  · exact ⟨x,mem3.mpr ⟨sub hx,xi,by omega⟩,by simp⟩

private theorem active_size (hard : ¬ Peel A P U) : 5 ≤ U.length :=
  Nat.lt_of_not_ge (fun low => hard (.stop low))

theorem stable (nd : U.Nodup) (sub : U ⊆ A) (hard : ¬ Peel A P U) :
    (∀ x ∈ U, Strong2 A P (U.erase x)) ∧
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Strong2 A (Positive [x,y] P) U) := by
  suffices go : ∀ n, ∀ V : List Nat, V.length = n → V.Nodup → V ⊆ A → ¬ Peel A P V →
      (∀ x ∈ V, Strong2 A P (V.erase x)) ∧
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → Strong2 A (Positive [x,y] P) V) from
    go _ U rfl nd sub hard
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V size nv sv strong
    have big := active_size strong
    have smaller (i) (hi : i ∈ V) (weak : ¬ Three (V.erase i) (link A P i)) :=
      ih (V.erase i).length (by rw [List.length_erase_of_mem hi]; omega)
        (V.erase i) rfl (nv.erase i) (List.erase_subset.trans sv)
        (fun peel => strong (.erase hi weak peel))
    have del (x) (hx : x ∈ V) : Strong2 A P (V.erase x) := by
      apply Strong2.mk (by rw [List.length_erase_of_mem hx]; omega)
      intro i hi few
      obtain ⟨ix,iv⟩ := nv.mem_erase_iff.mp hi
      have weak : ¬ Three (V.erase i) (link A P i) :=
        fun many => few (delete_one nv many x)
      rw [List.erase_comm x i]
      exact (smaller i iv weak).1 x (nv.mem_erase_iff.mpr ⟨Ne.symm ix,hx⟩)
    refine ⟨del,?_⟩
    intro x hx y hy xy
    apply Strong2.mk (by omega)
    intro i hi few
    by_cases ix : i = x
    · subst i
      exact (del x hx).mono (nv.erase x) (remove_inc nv (sv hx) (by simp) P)
    by_cases iy : i = y
    · subst i
      exact (del y hy).mono (nv.erase y) (remove_inc nv (sv hy) (by simp) P)
    have weak : ¬ Three (V.erase i) (link A P i) :=
      fun many => few (join_pair nv sv many hx hy xy (Ne.symm ix) (Ne.symm iy))
    exact (smaller i hi weak).2 x (nv.mem_erase_iff.mpr ⟨Ne.symm ix,hx⟩)
      y (nv.mem_erase_iff.mpr ⟨Ne.symm iy,hy⟩) xy

theorem hard_lower (nd : U.Nodup) (sub : U ⊆ A) (hard : ¬ Peel A P U)
    (inc : Includes A U P Q) (t : Tree h Q) : U.length ≤ h + 1 := by
  induction t generalizing U with
  | leaf one =>
    have size := active_size hard
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil U (List.ne_nil_of_length_pos (by omega))
    have s := ((stable nd sub hard).1 x hx).mono (nd.erase x) (inc.restrict List.erase_subset)
    exact False.elim (s.not_unique (nd.erase x) (List.erase_subset.trans sub) one)
  | @ask h Q q no yes ihno ihyes =>
    by_cases out : ∃ y ∈ q, y ∈ A ∧ y ∉ U
    · obtain ⟨y,yq,ya,yu⟩ := out
      have add := remove_inc nd ya yq Q
      rw [List.erase_of_not_mem yu] at add
      have bnd := ihyes nd sub hard (fun i hi j hj k hk ij ik jk m =>
        add i hi j hj k hk ij ik jk (inc i hi j hj k hk ij ik jk m))
      omega
    have inU (i) (iq : i ∈ q) (ia : i ∈ A) : i ∈ U :=
      Classical.byContradiction (fun iu => out ⟨i,iq,ia,iu⟩)
    by_cases hit : ∃ x ∈ q, x ∈ U
    · obtain ⟨x,xq,xu⟩ := hit
      by_cases plural : ∃ y ∈ q, y ∈ U ∧ x ≠ y
      · obtain ⟨y,yq,yu,xy⟩ := plural
        have paid := (stable nd sub hard).2 x xu y yu xy
        have all : Includes A U (Positive [x,y] P) (Positive q Q) := by
          intro i hi j hj k hk ij ik jk m
          obtain ⟨p,z,zx,zq⟩ := m
          refine ⟨inc i hi j hj k hk ij ik jk p,z,zx,?_⟩
          simp at zq
          rcases zq with rfl | rfl
          · exact xq
          · exact yq
        exact (paid.mono nd all).lower nd sub yes
      by_cases many : Three (U.erase x) (link A P x)
      · obtain ⟨f,three,cov⟩ := witnesses many
        have bnd : (U.erase x).length ≤ h+1 := by
          apply lower_three no (nd.erase x) (in_rest nd sub x) three
          intro i hi j hj diff
          obtain ⟨ix,iu⟩ := nd.mem_erase_iff.mp hi
          obtain ⟨jx,ju⟩ := nd.mem_erase_iff.mp hj
          refine ⟨inc x xu i iu j ju (Ne.symm ix) (Ne.symm jx)
            (fun e => diff (congrArg f e)) (cov i hi j hj diff),?_⟩
          rintro ⟨z,m,zq⟩
          obtain ⟨za,zx,_⟩ := mem3.mp m
          exact plural ⟨z,zq,inU z zq za,Ne.symm zx⟩
        rw [List.length_erase_of_mem xu] at bnd
        omega
      have next : ¬ Peel A P (U.erase x) := fun cont => hard (.erase xu many cont)
      have add := remove_inc nd (sub xu) xq Q
      have old := inc.restrict (List.erase_subset (l := U) (a := x))
      have bnd := ihyes (nd.erase x) (List.erase_subset.trans sub) next
        (fun i hi j hj k hk ij ik jk m =>
          add i hi j hj k hk ij ik jk (old i hi j hj k hk ij ik jk m))
      rw [List.length_erase_of_mem xu] at bnd
      omega
    · have all : Includes A U P (fun X => Q X ∧ ¬ Touch q X) := by
        intro i hi j hj k hk ij ik jk m
        refine ⟨inc i hi j hj k hk ij ik jk m,?_⟩
        rintro ⟨z,zx,zq⟩
        exact hit ⟨z,zq,inU z zq (mem3.mp zx).1⟩
      have bnd := ihno nd sub hard all
      omega

/-! ## Building the tree from a deletion order -/

private theorem nd3 (nd : A.Nodup) (i j k : Nat) : (bad3 A i j k).Nodup :=
  List.Pairwise.filter _ (List.Pairwise.filter _ nd)

private theorem len3 (nd : A.Nodup) (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (bad3 A i j k).length = A.length - 3 := by
  have ni := nd.erase i
  have nj := ni.erase j
  have per : (bad3 A i j k).Perm (((A.erase i).erase j).erase k) := by
    apply (List.perm_ext_iff_of_nodup (nd3 nd _ _ _) (nj.erase k)).mpr
    intro x
    rw [mem3,nj.mem_erase_iff,ni.mem_erase_iff,nd.mem_erase_iff]
    grind
  rw [per.length_eq,List.length_erase_of_mem
      (ni.mem_erase_iff.mpr ⟨Ne.symm jk,nd.mem_erase_iff.mpr ⟨Ne.symm ik,hk⟩⟩),
      List.length_erase_of_mem (nd.mem_erase_iff.mpr ⟨Ne.symm ij,hj⟩),
      List.length_erase_of_mem hi]
  omega

private def project (U X : List Nat) := X.filter (fun i => i ∈ U)

private theorem mem_project : i ∈ project U X ↔ i ∈ X ∧ i ∈ U := by simp [project]

private theorem inputs_nd (na : A.Nodup) (hx : Inputs A U P X) : X.Nodup := by
  obtain ⟨i,_,j,_,k,_,_,_,_,_,per⟩ := hx
  exact (nd3 na i j k).perm per.symm

private theorem outside (hx : Inputs A U P X) (out : i ∉ U) : i ∈ X ↔ i ∈ A := by
  obtain ⟨a,ha,b,hb,c,hc,_,_,_,_,per⟩ := hx
  rw [per.mem_iff,mem3]
  exact ⟨fun m => m.1,fun ia => ⟨ia,fun e => out (e.symm ▸ ha),fun e => out (e.symm ▸ hb),
    fun e => out (e.symm ▸ hc)⟩⟩

private theorem lift_projection (na : A.Nodup) (t : Tree h Q)
    {F : List Nat → Prop} (orig : ∀ X, F X → Inputs A U P X)
    (legal : ∀ X, F X → Q (project U X)) : Tree h F := by
  apply Clique.transfer (project U) t legal
  · intro X Y hx hy per
    have ix := orig X hx
    have iy := orig Y hy
    apply (List.perm_ext_iff_of_nodup (inputs_nd na ix) (inputs_nd na iy)).mpr
    intro i
    by_cases iu : i ∈ U
    · simpa [mem_project,iu] using per.mem_iff (a := i)
    · exact (outside ix iu).trans (outside iy iu).symm
  · intro q
    refine ⟨project U q,?_⟩
    intro X _
    constructor
    · rintro ⟨i,m,iq⟩
      obtain ⟨ix,iu⟩ := mem_project.mp m
      exact ⟨i,ix,mem_project.mpr ⟨iq,iu⟩⟩
    · rintro ⟨i,ix,m⟩
      obtain ⟨iq,iu⟩ := mem_project.mp m
      exact ⟨i,mem_project.mpr ⟨ix,iu⟩,iq⟩

private theorem projected (na : A.Nodup) (nd : U.Nodup) (sub : U ⊆ A)
    (hx : Inputs A U P X) : Valid U (U.length-3) [] (project U X) := by
  have nx : (project U X).Nodup := List.Pairwise.filter _ (inputs_nd na hx)
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk,_,per⟩ := hx
  have eq : (project U X).Perm (bad3 U i j k) := by
    apply (List.perm_ext_iff_of_nodup nx (nd3 nd _ _ _)).mpr
    intro x
    rw [mem_project,per.mem_iff,mem3,mem3]
    exact ⟨fun m => ⟨m.2,m.1.2⟩,fun m => ⟨⟨sub m.1,m.2⟩,m.1⟩⟩
  exact ⟨nx,fun _ m => (mem_project.mp m).2,
    eq.length_eq.trans (len3 nd hi hj hk ij ik jk),by simp⟩

private theorem zero (n h : Nat) : Solvable n 0 h := by
  apply Can.leaf
  intro x y hx hy
  cases n <;> simp [masks] at hx hy <;> exact hx.trans hy.symm

private theorem small_free (n : Nat) (small : n ≤ 4) : Solvable n (n-3) (n-2) := by
  by_cases eq : n = 4
  · subst n
    exact pair_step (individual 2 1) (zero 3 0)
  · rw [show n-3 = 0 by omega]
    exact zero _ _

private theorem base (na : A.Nodup) (nd : U.Nodup) (sub : U ⊆ A) (small : U.length ≤ 4) :
    Tree (U.length-2) (Inputs A U P) := by
  have t := (PairGraph.solve_iff nd).mpr (small_free _ small)
  exact lift_projection na t (fun _ hx => hx) (fun _ hx => projected na nd sub hx)

private theorem orient (nd : U.Nodup) (sub : U ⊆ A) (xu : x ∈ U)
    (hx : Inputs A U P X) (good : x ∉ X) :
    ∃ j ∈ U.erase x, ∃ k ∈ U.erase x,
      j ≠ k ∧ P (bad3 A x j k) ∧ X.Perm (bad3 A x j k) := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,ok,per⟩ := hx
  by_cases xa : x = a
  · subst x
    exact ⟨b,nd.mem_erase_iff.mpr ⟨Ne.symm ab,hb⟩,c,
      nd.mem_erase_iff.mpr ⟨Ne.symm ac,hc⟩,bc,ok,per⟩
  by_cases xb : x = b
  · subst x
    rw [swap12] at ok per
    exact ⟨a,nd.mem_erase_iff.mpr ⟨ab,ha⟩,c,
      nd.mem_erase_iff.mpr ⟨Ne.symm bc,hc⟩,ac,ok,per⟩
  have xc : x = c := Classical.byContradiction
    (fun ne => good (per.mem_iff.mpr (mem3.mpr ⟨sub xu,xa,xb,ne⟩)))
  subst x
  rw [rotate] at ok per
  exact ⟨a,nd.mem_erase_iff.mpr ⟨ac,ha⟩,b,nd.mem_erase_iff.mpr ⟨bc,hb⟩,ab,ok,per⟩

private theorem negative (na : A.Nodup) (nd : U.Nodup) (sub : U ⊆ A) (xu : x ∈ U)
    (few : ¬ Three (U.erase x) (link A P x)) :
    Tree ((U.erase x).length-2) (fun X => Inputs A U P X ∧ ¬ Touch [x] X) := by
  have t := TwoGood.upper (link_sym A P x) few
  apply Clique.transfer (project (U.erase x)) t
  · rintro X ⟨hx,no⟩
    obtain ⟨i,hi,j,hj,ne,e,per⟩ := orient nd sub xu hx (by simpa [Touch] using no)
    refine ⟨i,hi,j,hj,ne,e,?_⟩
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (inputs_nd na hx))
      (List.Pairwise.filter _ (nd.erase x))).mpr
    intro z
    change z ∈ project (U.erase x) X ↔ z ∈ bad (U.erase x) i j
    rw [mem_project,per.mem_iff,mem3,mem_bad,nd.mem_erase_iff]
    exact ⟨fun m => ⟨m.2,m.1.2.2⟩,
      fun m => ⟨⟨sub m.1.2,m.1.1,m.2⟩,m.1⟩⟩
  · rintro X Y ⟨hx,nx⟩ ⟨hy,ny⟩ per
    apply (List.perm_ext_iff_of_nodup (inputs_nd na hx) (inputs_nd na hy)).mpr
    intro z
    by_cases zx : z = x
    · subst z
      exact iff_of_false (by simpa [Touch] using nx) (by simpa [Touch] using ny)
    by_cases zu : z ∈ U
    · have zm := nd.mem_erase_iff.mpr ⟨zx,zu⟩
      simpa [mem_project,zm] using per.mem_iff (a := z)
    · exact (outside hx zu).trans (outside hy zu).symm
  · intro q
    refine ⟨project (U.erase x) q,?_⟩
    intro X _
    simp only [Touch,mem_project]
    grind

theorem upper (na : A.Nodup) (nd : U.Nodup) (sub : U ⊆ A) (sequence : Peel A P U) :
    Tree (U.length-2) (Inputs A U P) := by
  induction sequence with
  | stop small => exact base na nd sub small
  | @erase U x xu few _ ih =>
    by_cases small : U.length ≤ 4
    · exact base na nd sub small
    rw [show U.length-2 = (U.erase x).length-2+1 by rw [List.length_erase_of_mem xu]; omega]
    apply Tree.ask [x]
    · exact negative na nd sub xu few
    · apply (ih (nd.erase x) (List.erase_subset.trans sub)).mono
      rintro X ⟨⟨i,hi,j,hj,k,hk,ok,ik,jk,p,per⟩,yes⟩
      have m : x ∈ X := by simpa [Touch] using yes
      obtain ⟨_,xi,xj,xk⟩ := mem3.mp (per.mem_iff.mp m)
      exact ⟨i,nd.mem_erase_iff.mpr ⟨Ne.symm xi,hi⟩,j,
        nd.mem_erase_iff.mpr ⟨Ne.symm xj,hj⟩,k,nd.mem_erase_iff.mpr ⟨Ne.symm xk,hk⟩,
        ok,ik,jk,p,per⟩

/-! ## The exact criterion -/

/-- Exact saving criterion for an arbitrary family of possible triples.
    P is evaluated on the canonical defective complement of each triple. -/
theorem boundary_iff (nd : A.Nodup) (large : 4 ≤ A.length) :
    Tree (A.length - 2) (Inputs A A P) ↔ Peel A P A := by
  constructor
  · intro t
    apply Classical.byContradiction
    intro hard
    have inc : Includes A A P (Inputs A A P) :=
      fun i hi j hj k hk ij ik jk p => ⟨i,hi,j,hj,k,hk,ij,ik,jk,p,.refl _⟩
    have bnd := hard_lower nd (List.Subset.refl _) hard inc t
    omega
  · exact upper nd nd (List.Subset.refl _)

/-- Individual testing is optimal exactly when no such deletion sequence
    reaches four labels. -/
theorem individual_iff (nd : A.Nodup) (large : 4 ≤ A.length) :
    (Tree (A.length-1) (Inputs A A P) ∧
      ∀ h < A.length-1, ¬ Tree h (Inputs A A P)) ↔ ¬ Peel A P A := by
  constructor
  · exact fun opt seq => opt.2 _ (by omega : A.length-2 < A.length-1)
      ((boundary_iff nd large).mpr seq)
  · intro hard
    constructor
    · have t := (PairGraph.solve_iff nd).mpr (individual A.length (A.length-3))
      exact lift_projection nd t (fun _ hx => hx)
        (fun _ hx => projected nd nd (List.Subset.refl _) hx)
    · intro h small t
      have inc : Includes A A P (Inputs A A P) :=
        fun i hi j hj k hk ij ik jk p => ⟨i,hi,j,hj,k,hk,ij,ik,jk,p,.refl _⟩
      have bnd := hard_lower nd (List.Subset.refl _) hard inc t
      omega

variable {R : List (List Nat)}

private theorem valid_inputs (nd : A.Nodup) (large : 3 ≤ A.length)
    (hx : Valid A (A.length-3) R X) : Inputs A A (Valid A (A.length-3) R) X := by
  obtain ⟨nx,sx,lx,ok⟩ := hx
  let f := fun x => decide (x ∈ X)
  let G := A.filter (fun x => !(f x))
  have mem (i) : i ∈ G ↔ i ∈ A ∧ i ∉ X := by simp [G,f]
  have per : (A.filter f).Perm X := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter f nd) nx).mpr
    intro i
    simp only [List.mem_filter,f,decide_eq_true_eq]
    exact ⟨fun m => m.2,fun m => ⟨sx m,m⟩⟩
  have len := (List.filter_append_perm f A).length_eq
  rw [List.length_append,per.length_eq,lx] at len
  change A.length-3 + G.length = A.length at len
  have three : G.length = 3 := by omega
  have ng : G.Nodup := List.Pairwise.filter _ nd
  obtain ⟨i,j,k,eq⟩ : ∃ i j k, G = [i,j,k] := by
    match G with
    | [] => simp at three
    | [_] => simp at three
    | [_,_] => simp at three
    | i :: j :: k :: L =>
      simp at three
      exact ⟨i,j,k,by simp [three]⟩
  rw [eq] at ng
  simp at ng
  have mem' (z) : z = i ∨ z = j ∨ z = k ↔ z ∈ A ∧ z ∉ X := by
    simpa [eq] using mem z
  have pi := ((mem' i).mp (by simp)).1
  have pj := ((mem' j).mp (by simp)).1
  have pk := ((mem' k).mp (by simp)).1
  have px : X.Perm (bad3 A i j k) := by
    apply (List.perm_ext_iff_of_nodup nx (nd3 nd _ _ _)).mpr
    intro z
    rw [mem3]
    constructor
    · intro zx
      have ne : ¬ (z = i ∨ z = j ∨ z = k) := fun or => ((mem' z).mp or).2 zx
      exact ⟨sx zx,by omega⟩
    · rintro ⟨za,zi,zj,zk⟩
      apply Classical.byContradiction
      intro miss
      have := (mem' z).mpr ⟨za,miss⟩
      omega
  refine ⟨i,pi,j,pj,k,pk,ng.1.1,ng.1.2,ng.2,?_,px⟩
  refine ⟨nx.perm px,px.symm.subset.trans sx,px.length_eq.symm.trans lx,?_⟩
  intro p hp
  obtain ⟨z,zx,zp⟩ := ok p hp
  exact ⟨z,px.subset zx,zp⟩

/-- Arbitrary known positive pools in the standard list model. -/
theorem pools_boundary (nd : A.Nodup) (large : 4 ≤ A.length) :
    Solve (A.length-2) A (A.length-3) R ↔ Peel A (Valid A (A.length-3) R) A := by
  constructor
  · intro t
    apply Classical.byContradiction
    intro hard
    have bnd := hard_lower nd (List.Subset.refl _) hard
      (fun _ _ _ _ _ _ _ _ _ m => m) t
    omega
  · exact fun seq => ((boundary_iff nd large).mpr seq).mono (fun _ => valid_inputs nd (by omega))

theorem pools_individual (nd : A.Nodup) (large : 4 ≤ A.length) :
    (Solve (A.length-1) A (A.length-3) R ∧ ∀ h < A.length-1, ¬ Solve h A (A.length-3) R) ↔
      ¬ Peel A (Valid A (A.length-3) R) A := by
  constructor
  · exact fun opt seq => opt.2 _ (by omega : A.length-2 < A.length-1)
      ((pools_boundary nd large).mpr seq)
  · intro hard
    constructor
    · have old := (PairGraph.solve_iff nd).mpr (individual A.length (A.length-3))
      exact Tree.mono old (fun X hx => ⟨hx.1,hx.2.1,hx.2.2.1,by simp⟩)
    · intro h small t
      have bnd := hard_lower nd (List.Subset.refl _) hard
        (fun _ _ _ _ _ _ _ _ _ m => m) t
      omega

#print axioms joint
#print axioms Strong2.lower
#print axioms stable
#print axioms hard_lower
#print axioms boundary_iff
#print axioms individual_iff
#print axioms pools_boundary
#print axioms pools_individual

end HHW.ThreeExact
