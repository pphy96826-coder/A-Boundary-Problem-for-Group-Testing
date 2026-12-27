import Multi.Free
import Clique.Exact

/-!
A local criterion for the costs of several expansions to add on every
outside history. At the last informative test, either one of the two
inputs pays every charge or there would be a third surviving input.
-/

namespace HHW.Clique.Multi

open Lower

variable {x y a h : Nat} {U X Y Z q J N : List Nat} {R : List (List Nat)}
  {B B' : Nat → Prop} {P : List Nat → Prop} {w : Nat → Nat}

/-- The part visible when two labels are protected. They may coincide. -/
def visible (x y : Nat) (X : List Nat) : List Nat :=
  X.filter (fun i => decide (i ≠ x ∧ i ≠ y))

theorem mem_visible : a ∈ visible x y X ↔ a ∈ X ∧ a ≠ x ∧ a ≠ y := by
  simp [visible]

/-- A third candidate compatible with every test avoiding x and y
    on which X and Y agree. -/
def Alternative (x y : Nat) (X Y Z : List Nat) : Prop :=
  ¬ Z.Perm X ∧ ¬ Z.Perm Y ∧ Z ⊆ X ++ Y ∧
    (visible x y X ⊆ Z ∨ visible x y Y ⊆ Z)

/-- The criterion is tested on ordered pairs of inputs. If they can
    be distinguished away from x and y, there must be a third candidate. -/
def Third (B : Nat → Prop) (P : List Nat → Prop) : Prop :=
  ∀ X Y, P X → P Y → ∀ x ∈ X, B x → ∀ y ∈ Y, B y →
    ∀ a ∈ Y, a ∉ X → a ≠ x → a ≠ y → ∃ Z, P Z ∧ Alternative x y X Y Z

theorem Alternative.miss (z : Alternative x y X Y Z)
    (nx : ¬ Touch q X) (ny : ¬ Touch q Y) : ¬ Touch q Z := by
  rintro ⟨i,iz,iq⟩
  rcases List.mem_append.mp (z.2.2.1 iz) with ix | iy
  · exact nx ⟨i,ix,iq⟩
  · exact ny ⟨i,iy,iq⟩

theorem Alternative.hit (z : Alternative x y X Y Z) (ox : x ∉ q) (oy : y ∉ q)
    (tx : Touch q X) (ty : Touch q Y) : Touch q Z := by
  have get (W : List Nat) (sub : visible x y W ⊆ Z) (hit : Touch q W) : Touch q Z := by
    obtain ⟨i,iw,iq⟩ := hit
    exact ⟨i,sub (mem_visible.mpr ⟨iw,fun e => ox (e ▸ iq),fun e => oy (e ▸ iq)⟩),iq⟩
  exact z.2.2.2.elim (fun sub => get _ sub tx) (fun sub => get _ sub ty)

theorem Third.restrict (c : Third B P) (sub : ∀ i, B' i → B i)
    (out : ∀ i, B' i → ∀ q ∈ R, i ∉ q) :
    Third B' (Residual P N R) := by
  intro X Y hx hy x ix bx y iy by' a ay ax neq ne'
  obtain ⟨Z,pz,z⟩ := c X Y hx.1 hy.1 x ix (sub x bx) y iy (sub y by') a ay ax neq ne'
  exact ⟨Z,⟨pz,z.miss hx.2.1 hy.2.1,fun q qm =>
    z.hit (out x bx q qm) (out y by' q qm) (hx.2.2 q qm) (hy.2.2 q qm)⟩,z⟩

private def Active (U : List Nat) (w : Nat → Nat) (J : List Nat) (i : Nat) : Prop :=
  i ∈ U ∧ 0 < w i ∧ i ∉ J

private theorem Third.no (c : Third (Active U w J) P) (q : List Nat) :
    Third (Active U w (q ++ J)) (fun X => P X ∧ ¬ Touch q X) := by
  have sub (i) (b : Active U w (q ++ J) i) : Active U w J i :=
    ⟨b.1,b.2.1,fun m => b.2.2 (List.mem_append.mpr (.inr m))⟩
  intro X Y hx hy x ix bx y iy by' a ay ax neq ne'
  obtain ⟨Z,pz,z⟩ := c X Y hx.1 hy.1 x ix (sub x bx) y iy (sub y by') a ay ax neq ne'
  exact ⟨Z,⟨pz,z.miss hx.2 hy.2⟩,z⟩

private theorem Third.yes (c : Third (Active U w J) P) (q : List Nat) :
    Third (Active U w (q ++ J)) (fun X => P X ∧ Touch q X) := by
  have sub (i) (b : Active U w (q ++ J) i) : Active U w J i :=
    ⟨b.1,b.2.1,fun m => b.2.2 (List.mem_append.mpr (.inr m))⟩
  have out (i) (b : Active U w (q ++ J) i) : i ∉ q :=
    fun m => b.2.2 (List.mem_append.mpr (.inl m))
  intro X Y hx hy x ix bx y iy by' a ay ax neq ne'
  obtain ⟨Z,pz,z⟩ := c X Y hx.1 hy.1 x ix (sub x bx) y iy (sub y by') a ay ax neq ne'
  exact ⟨Z,⟨pz,z.hit (out x bx) (out y by') hx.2 hy.2⟩,z⟩

private theorem bill_full (full : ∀ i ∈ X, ¬ Active U w J i) :
    bill w J X U = total w U := by
  induction U with
  | nil => rfl
  | cons i U ih =>
    have rest : ∀ j ∈ X, ¬ Active U w J j :=
      fun j jx b => full j jx ⟨.tail _ b.1,b.2⟩
    rw [bill,total_cons,ih rest]
    split
    · rfl
    · rename_i miss
      have ix : i ∈ X := Classical.byContradiction (fun m => miss (.inr m))
      have zero := Nat.eq_zero_of_not_pos (fun p =>
        full i ix ⟨.head _,p,fun m => miss (.inl m)⟩)
      rw [zero]

private theorem Priced.underpaid (t : Priced U w h J P) (lt : h < total w U) (px : P X) :
    ∃ i ∈ X, Active U w J i := by
  induction t with
  | leaf _ pay =>
    apply Classical.byContradiction
    intro none
    have all : ∀ i ∈ X, ¬ Active U w _ i := fun i m b => none ⟨i,m,b⟩
    exact Nat.not_le_of_gt lt (by rw [← bill_full all]; exact pay X px)
  | @ask k J P q _ _ l r =>
    have small : k < total w U := by omega
    have next : ∃ i ∈ X, Active U w (q ++ J) i := by
      by_cases hit : Touch q X
      · exact r small ⟨px,hit⟩
      · exact l small ⟨px,hit⟩
    obtain ⟨i,ix,b⟩ := next
    exact ⟨i,ix,b.1,b.2.1,fun m => b.2.2 (List.mem_append.mpr (.inr m))⟩

private theorem Priced.subtract_third (t : Priced U w h J P)
    (c : Third (Active U w J) P) :
    Tree (h - total w U) P ∧ (Ambiguous P → total w U < h) := by
  induction t with
  | leaf one _ =>
    refine ⟨.leaf one,?_⟩
    rintro ⟨X,Y,px,py,ne⟩
    exact False.elim (ne (one X Y px py))
  | @ask h J P q no yes l r =>
    obtain ⟨ln,ls⟩ := l (c.no q)
    obtain ⟨ry,rs⟩ := r (c.yes q)
    by_cases le : total w U ≤ h
    · rw [show h+1-total w U = h-total w U+1 by omega]
      exact ⟨.ask q ln ry,fun _ => by omega⟩
    have lt : h < total w U := by omega
    have zero : h-total w U = 0 := by omega
    rw [zero] at ln ry
    have impossible (X Y) (px : P X) (py : P Y) (nx : ¬ Touch q X) (ty : Touch q Y) :
        False := by
      obtain ⟨x,ix,bx⟩ := no.underpaid lt ⟨px,nx⟩
      obtain ⟨y,iy,by'⟩ := yes.underpaid lt ⟨py,ty⟩
      obtain ⟨a,ay,aq⟩ := ty
      have ax : a ∉ X := fun m => nx ⟨a,m,aq⟩
      obtain ⟨Z,pz,z⟩ := c X Y px py x ix
        ⟨bx.1,bx.2.1,fun m => bx.2.2 (List.mem_append.mpr (.inr m))⟩ y iy
        ⟨by'.1,by'.2.1,fun m => by'.2.2 (List.mem_append.mpr (.inr m))⟩ a ay ax
        (fun e => ax (e.symm ▸ ix))
        (fun e => by'.2.2 (List.mem_append.mpr (.inl (e ▸ aq))))
      by_cases hit : Touch q Z
      · exact z.2.1 (Pair.zero_unique ry ⟨pz,hit⟩ ⟨py,a,ay,aq⟩)
      · exact z.1 (Pair.zero_unique ln ⟨pz,hit⟩ ⟨px,nx⟩)
    have one (X Y) (px : P X) (py : P Y) : X.Perm Y := by
      by_cases tx : Touch q X <;> by_cases ty : Touch q Y
      · exact Pair.zero_unique ry ⟨px,tx⟩ ⟨py,ty⟩
      · exact False.elim (impossible Y X py px ty tx)
      · exact False.elim (impossible X Y px py tx ty)
      · exact Pair.zero_unique ln ⟨px,tx⟩ ⟨py,ty⟩
    refine ⟨.leaf one,?_⟩
    rintro ⟨X,Y,px,py,ne⟩
    exact False.elim (ne (one X Y px py))

/-- Full addition on a nontrivial candidate family. -/
def Additive (U : List Nat) (w : Nat → Nat) (P : List Nat → Prop) : Prop :=
  ∀ h, Priced U w h [] P ↔ total w U ≤ h ∧ Tree (h-total w U) P

theorem Third.additive (c : Third B P) (supp : ∀ i ∈ U, 0 < w i → B i)
    (amb : Ambiguous P) : Additive U w P := by
  intro h
  constructor
  · intro t
    have active : Third (Active U w []) P := by
      intro X Y px py x ix bx y iy by' a ay ax neq ne'
      exact c X Y px py x ix (supp x bx.1 bx.2.1) y iy
        (supp y by'.1 by'.2.1) a ay ax neq ne'
    obtain ⟨tr,lt⟩ := t.subtract_third active
    exact ⟨Nat.le_of_lt (lt amb),tr⟩
  · rintro ⟨le,tr⟩
    have result := priced_upper tr w U []
    rwa [Nat.sub_add_cancel le] at result

#print axioms Third.additive

end HHW.Clique.Multi
