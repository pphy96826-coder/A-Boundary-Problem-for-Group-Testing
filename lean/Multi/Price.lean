import Clique.Base

/-!
A weighted OR decision tree pays one unit per test. At the leaf it pays
an additional w(i) for every distinct label i which was tested or is
good. A local description instead allows paying w(i) one unit at a
time. These two optimization problems have the same feasibility sets.
-/

namespace HHW.Clique.Multi

open Lower

variable {x h : Nat} {w : Nat → Nat} {U X Y A B J q : List Nat}
  {P : List Nat → Prop}

/-- J records all tested labels. Each label of U is counted at most once. -/
def bill (w : Nat → Nat) (J X : List Nat) : List Nat → Nat
  | [] => 0
  | i :: U => (if i ∈ J ∨ i ∉ X then w i else 0) + bill w J X U

def lowerPrice (w : Nat → Nat) (x i : Nat) : Nat :=
  if i = x then w i - 1 else w i

/-- An ordinary OR tree with a path-dependent surcharge at each leaf. -/
inductive Priced (U : List Nat) (w : Nat → Nat) :
    Nat → List Nat → (List Nat → Prop) → Prop where
  | leaf {h : Nat} {J : List Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y)
      (pay : ∀ X, P X → bill w J X U ≤ h) : Priced U w h J P
  | ask {h : Nat} {J : List Nat} {P : List Nat → Prop} (q : List Nat)
      (no : Priced U w h (q ++ J) (fun X => P X ∧ ¬ Touch q X))
      (yes : Priced U w h (q ++ J) (fun X => P X ∧ Touch q X)) : Priced U w (h+1) J P

/-- An equivalent local model. A positive price can be decreased by one
    at cost one. An actual query can use only labels of price zero.
    At a leaf every label that might be good must have price zero. -/
inductive Plan (U : List Nat) : (Nat → Nat) → Nat → (List Nat → Prop) → Prop where
  | done {w : Nat → Nat} {h : Nat} {P : List Nat → Prop}
      (one : ∀ X Y, P X → P Y → X.Perm Y)
      (forced : ∀ x ∈ U, 0 < w x → ∀ X, P X → x ∈ X) : Plan U w h P
  | pay {w : Nat → Nat} {h : Nat} {P : List Nat → Prop} (x : Nat) (mem : x ∈ U)
      (pos : 0 < w x) (tail : Plan U (lowerPrice w x) h P) : Plan U w (h+1) P
  | ask {w : Nat → Nat} {h : Nat} {P : List Nat → Prop} (q : List Nat)
      (free : ∀ x ∈ U, x ∈ q → w x = 0)
      (no : Plan U w h (fun X => P X ∧ ¬ Touch q X))
      (yes : Plan U w h (fun X => P X ∧ Touch q X)) : Plan U w (h+1) P

private theorem bill_out (out : x ∉ U) :
    bill (lowerPrice w x) J X U = bill w J X U := by
  induction U with
  | nil => rfl
  | cons i U ih =>
    have ne : i ≠ x := fun e => out (e ▸ List.mem_cons_self)
    rw [bill, bill, ih (fun m => out (.tail _ m)), show lowerPrice w x i = w i from if_neg ne]

private theorem bill_step (nd : U.Nodup) (mem : x ∈ U) (pos : 0 < w x) :
    bill (lowerPrice w x) J X U + (if x ∈ J ∨ x ∉ X then 1 else 0) = bill w J X U := by
  induction U with
  | nil => contradiction
  | cons i U ih =>
    obtain ⟨out, nu⟩ := List.nodup_cons.mp nd
    rw [bill, bill]
    rcases List.mem_cons.mp mem with rfl | m
    · rw [bill_out out, show lowerPrice w x x = w x-1 from if_pos rfl]
      split <;> omega
    · have ne : i ≠ x := fun e => out (e.symm ▸ m)
      rw [show lowerPrice w x i = w i from if_neg ne, Nat.add_assoc, ih nu m]

private theorem bill_lower (mem : x ∈ U) (used : x ∈ J ∨ x ∉ X) :
    w x ≤ bill w J X U := by
  induction U with
  | nil => contradiction
  | cons i U ih =>
    rw [bill]
    rcases List.mem_cons.mp mem with rfl | m
    · rw [if_pos used]
      omega
    · have := ih m
      omega

private theorem bill_none (forced : ∀ x ∈ U, 0 < w x → x ∈ X) :
    bill w [] X U = 0 := by
  induction U with
  | nil => rfl
  | cons i U ih =>
    rw [bill, ih (fun x m => forced x (.tail _ m))]
    have := forced i (.head _)
    by_cases ix : i ∈ X
    · simp [ix]
    · have zero : w i = 0 := Nat.eq_zero_of_not_pos (fun ip => ix (this ip))
      simp [zero]

private theorem bill_agree (same : ∀ i ∈ U, 0 < w i → (i ∈ A ↔ i ∈ B)) :
    bill w A X U = bill w B X U := by
  induction U with
  | nil => rfl
  | cons i U ih =>
    rw [bill, bill, ih (fun j m => same j (.tail _ m))]
    by_cases pos : 0 < w i
    · simp only [same i (.head _) pos]
    · rw [show w i = 0 by omega]
      simp

private theorem change_record (t : Priced U w h A P)
    (same : ∀ i ∈ U, 0 < w i → (i ∈ A ↔ i ∈ B)) : Priced U w h B P := by
  induction t generalizing B with
  | leaf one pay =>
    exact .leaf one (fun X px => by rw [← bill_agree same]; exact pay X px)
  | @ask _ A _ q _ _ no yes =>
    have step : ∀ i ∈ U, 0 < w i → (i ∈ q ++ A ↔ i ∈ q ++ B) := by
      intro i im ip
      rw [List.mem_append, List.mem_append, same i im ip]
    exact .ask q (no step) (yes step)

private theorem add_price (nd : U.Nodup) (mem : x ∈ U) (pos : 0 < w x)
    (t : Priced U (lowerPrice w x) h J P) : Priced U w (h+1) J P := by
  induction t with
  | @leaf _ A _ one pay =>
    refine .leaf one ?_
    intro X px
    have := pay X px
    rw [← bill_step nd mem pos]
    split <;> omega
  | ask q _ _ no yes => exact .ask q no yes

theorem Plan.priced (t : Plan U w h P) (nd : U.Nodup) : Priced U w h [] P := by
  induction t with
  | done one forced =>
    exact .leaf one (fun X px => by
      rw [bill_none (fun x m ip => forced x m ip X px)]
      exact Nat.zero_le _)
  | pay _ mem pos _ ih => exact add_price nd mem pos ih
  | @ask w _ _ q free _ _ no yes =>
    have same : ∀ i ∈ U, 0 < w i → (i ∈ [] ↔ i ∈ q ++ []) := by
      intro i im ip
      have out : i ∉ q := fun m => Nat.ne_of_gt ip (free i im m)
      simp [out]
    exact .ask q (change_record no same) (change_record yes same)

private theorem unpay_root (_nd : U.Nodup) (mem : x ∈ U) (pos : 0 < w x)
    (used : x ∈ q ++ J)
    (no : Priced U w h (q ++ J) (fun X => P X ∧ ¬ Touch q X))
    (yes : Priced U w h (q ++ J) (fun X => P X ∧ Touch q X))
    (down : Priced U (lowerPrice w x) (h-1) (q ++ J) (fun X => P X ∧ ¬ Touch q X))
    (up : Priced U (lowerPrice w x) (h-1) (q ++ J) (fun X => P X ∧ Touch q X)) :
    Priced U (lowerPrice w x) h J P := by
  cases h with
  | succ h => exact .ask q down up
  | zero =>
    have impossible : ∀ X, P X → False := by
      intro X px
      have le : bill w (q ++ J) X U ≤ 0 := by
        by_cases test : Touch q X
        · cases yes with | leaf _ pay => exact pay X ⟨px,test⟩
        · cases no with | leaf _ pay => exact pay X ⟨px,test⟩
      exact (Nat.not_le_of_gt pos) (Nat.le_trans (bill_lower mem (.inl used)) le)
    exact .leaf (fun X _ px _ => False.elim (impossible X px))
      (fun X px => False.elim (impossible X px))

private theorem drop_price (nd : U.Nodup) (mem : x ∈ U) (pos : 0 < w x)
    (t : Priced U w h J P) (used : x ∈ J) :
    Priced U (lowerPrice w x) (h-1) J P := by
  induction t with
  | leaf one pay =>
    refine .leaf one ?_
    intro X px
    have le := pay X px
    rw [← bill_step nd mem pos, if_pos (.inl used)] at le
    omega
  | ask q no yes down up =>
    have next : x ∈ q ++ _ := List.mem_append.mpr (.inr used)
    exact unpay_root nd mem pos next no yes (down next) (up next)

private theorem finish_one (nd : U.Nodup) (one : ∀ X Y, P X → P Y → X.Perm Y)
    (pay : ∀ X, P X → bill w J X U ≤ h) : Plan U w h P := by
  induction h generalizing w with
  | zero =>
    refine .done one ?_
    intro i im pos X px
    apply Classical.byContradiction
    intro out
    exact (Nat.not_le_of_gt pos) (Nat.le_trans (bill_lower im (.inr out)) (pay X px))
  | succ h ih =>
    by_cases forced : ∀ i ∈ U, 0 < w i → ∀ X, P X → i ∈ X
    · exact .done one forced
    · simp only [Classical.not_forall] at forced
      obtain ⟨i,im,ip,X,px,out⟩ := forced
      refine .pay i im ip (ih ?_)
      intro Y py
      have iy : i ∉ Y := fun m => out ((one Y X py px).subset m)
      have le := pay Y py
      rw [← bill_step nd im ip, if_pos (.inr iy)] at le
      omega

theorem Priced.plan (t : Priced U w h J P) (nd : U.Nodup) : Plan U w h P := by
  induction h generalizing J w P with
  | zero =>
    cases t with | leaf one pay => exact finish_one nd one pay
  | succ h ih =>
    cases t with
    | leaf one pay => exact finish_one nd one pay
    | ask q no yes =>
      by_cases free : ∀ i ∈ U, i ∈ q → w i = 0
      · exact .ask q free (ih no) (ih yes)
      · simp only [Classical.not_forall] at free
        obtain ⟨i,im,iq,ne⟩ := free
        have ip : 0 < w i := Nat.pos_of_ne_zero ne
        have next : i ∈ q ++ J := List.mem_append.mpr (.inl iq)
        exact .pay i im ip (ih (unpay_root nd im ip next no yes
          (drop_price nd im ip no next) (drop_price nd im ip yes next)))

theorem priced_iff_plan (nd : U.Nodup) : Priced U w h [] P ↔ Plan U w h P :=
  ⟨fun t => t.plan nd, fun t => t.priced nd⟩

#print axioms priced_iff_plan

end HHW.Clique.Multi
