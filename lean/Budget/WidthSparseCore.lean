import Budget.CapGrowth
import Budget.EqualFamily
import Budget.Comparison

/-!
A state consists of disjoint positive triples and a path of positive
pairs attached to the first triple. We store the path in reverse order.
The terminal states are solved without assumptions on unused items.
-/

namespace HHW.Budget.WidthSparse

open HHW.Lower (Touch)

structure Triple where
  a : Nat
  b : Nat
  c : Nat

abbrev Blocks := List Triple

def deck : Blocks → List Nat
  | [] => []
  | t :: R => t.a :: t.b :: t.c :: deck R

def tip : Blocks → Nat
  | [] => 0
  | t :: _ => t.a

def hits : Blocks → List Nat → Prop
  | [], _ => True
  | t :: R, X => (t.a ∈ X ∨ t.b ∈ X ∨ t.c ∈ X) ∧ hits R X

def walk (R : Blocks) : List Nat → List Nat → Prop
  | [], _ => True
  | x :: P, X => (x ∈ X ∨ P.headD (tip R) ∈ X) ∧ walk R P X

def core (d : Nat) (R : Blocks) (P X : List Nat) : Prop :=
  X.Nodup ∧ X.length = d ∧ hits R X ∧ walk R P X

def state (d : Nat) (R : Blocks) (P U X : List Nat) : Prop :=
  core d R P X ∧ X ⊆ P ++ deck R ++ U

variable {h d x y : Nat} {R : Blocks} {P U X : List Nat} {Q : List Nat → Prop}

@[simp] theorem deckLength (R : Blocks) : (deck R).length = 3 * R.length := by
  induction R with
  | nil => rfl
  | cons t R ih => simp [deck, ih]; omega

theorem one {a : Nat} : Touch [a] X ↔ a ∈ X := by simp [Touch]

theorem two {a b : Nat} : Touch [a,b] X ↔ a ∈ X ∨ b ∈ X := by
  rw [HHW.Lower.Pair.cons_touch, one]

theorem three {a b c : Nat} : Touch [a,b,c] X ↔ a ∈ X ∨ b ∈ X ∨ c ∈ X := by
  rw [HHW.Lower.Pair.cons_touch, two]

private theorem eraseHits (nd : X.Nodup) (hx : hits R X) (out : x ∉ deck R) :
    hits R (X.erase x) := by
  induction R with
  | nil => trivial
  | cons t R ih =>
    simp only [hits] at hx ⊢
    simp only [deck, List.mem_cons] at out
    refine ⟨?_, ih hx.2 (by grind)⟩
    simp only [nd.mem_erase_iff]
    grind

private theorem eraseWalk (nd : X.Nodup) (hx : walk R P X)
    (out : x ∉ P) (tipOut : x ≠ tip R) : walk R P (X.erase x) := by
  induction P with
  | nil => trivial
  | cons j P ih =>
    simp only [walk] at hx ⊢
    simp only [List.mem_cons] at out
    refine ⟨?_, ih hx.2 (by grind)⟩
    have ne : P.headD (tip R) ≠ x := by
      cases P <;> simp only [List.mem_cons, List.headD] at * <;> grind
    simp only [nd.mem_erase_iff]
    grind

theorem reduce (s : core (d+1) R P X) (inside : x ∈ X) (out : x ∉ P ++ deck R)
    (legal : P = [] ∨ R ≠ []) : core d R P (X.erase x) := by
  rw [List.mem_append] at out
  obtain ⟨nd, len, hx, wx⟩ := s
  refine ⟨nd.erase _, ?_, eraseHits nd hx (by grind), ?_⟩
  · rw [List.length_erase_of_mem inside, len, Nat.add_sub_cancel]
  · rcases legal with rfl|nonempty
    · trivial
    · apply eraseWalk nd wx (by grind)
      cases R with
      | nil => contradiction
      | cons t R =>
        simp only [deck, List.mem_cons, tip] at *
        grind

/-- A positive pair allows us to remove one defective after a single question. -/
theorem pick (t : Tree 0 h (core d R P)) (legal : P = [] ∨ R ≠ [])
    (outX : x ∉ P ++ deck R) (outY : y ∉ P ++ deck R)
    (more : ∀ X, Q X → core (d+1) R P X ∧ (x ∈ X ∨ y ∈ X)) :
    Tree 0 (h+1) Q := by
  refine Tree.ask [x] (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · apply restore (a := y) t
    rintro X ⟨q, no⟩
    obtain ⟨s, hit⟩ := more X q
    have yes := hit.resolve_left (mt one.mpr no)
    exact ⟨s.1, yes, reduce s yes outY legal⟩
  · apply restore (a := x) t
    rintro X ⟨q, yes⟩
    have s := (more X q).1
    exact ⟨s.1, one.mp yes, reduce s (one.mp yes) outX legal⟩

/-- With one disjoint positive triple per defective, two questions per triple suffice. -/
theorem full (R : Blocks) (nd : (deck R).Nodup) :
    Tree 0 (2*R.length) (core R.length R []) := by
  induction R with
  | nil =>
    apply Tree.leaf
    intro X Y hx hy
    have ex := List.eq_nil_of_length_eq_zero hx.2.1
    have ey := List.eq_nil_of_length_eq_zero hy.2.1
    rw [ex, ey]
  | cons t R ih =>
    simp only [deck, List.nodup_cons, List.mem_cons] at nd
    have next := ih nd.2.2.2
    rw [List.length_cons, Nat.mul_succ]
    refine Tree.ask [t.a] (Nat.le_refl _) (.inl (by simp)) ?_ ?_
    · apply pick (x := t.b) (y := t.c) next (.inl rfl) (by simp; grind) (by simp; grind)
      rintro X ⟨⟨nx,len,hx,_⟩,no⟩
      have hh := (show (t.a ∈ X ∨ t.b ∈ X ∨ t.c ∈ X) ∧ hits R X from hx)
      exact ⟨⟨nx, len, hh.2, trivial⟩, hh.1.resolve_left (mt one.mpr no)⟩
    · apply restore (a := t.a) (next.lift (Nat.le_succ _))
      rintro X ⟨⟨nx,len,hx,_⟩,yes⟩
      have hh := (show (t.a ∈ X ∨ t.b ∈ X ∨ t.c ∈ X) ∧ hits R X from hx)
      have s : core (R.length+1) R [] X := ⟨nx,len,hh.2,trivial⟩
      exact ⟨nx, one.mp yes, reduce s (one.mp yes) (by simp; grind) (.inl rfl)⟩

/-- At the end of a nonempty even path, the last pair and the first triple can
    be resolved jointly in two questions. The pair is written in reverse order. -/
private theorem joined (t : Triple) (R : Blocks) (y x : Nat)
    (nd : (y :: x :: deck (t :: R)).Nodup) :
    Tree 0 (2 * R.length + 2) (core (R.length+2) (t :: R) [y,x]) := by
  simp only [deck, List.nodup_cons, List.mem_cons] at nd
  have next := full R nd.2.2.2.2.2
  refine Tree.ask [t.a] (Nat.le_refl _) (.inl (by simp)) ?_ ?_
  · let Q (X : List Nat) := core (R.length+1) R [] X ∧ (t.b ∈ X ∨ t.c ∈ X)
    have tail : Tree 0 (2 * R.length + 1) Q :=
      pick (x := t.b) (y := t.c) next (.inl rfl) (by simp; grind) (by simp; grind)
        (fun _ q => q)
    apply restore (a := x) tail
    rintro X ⟨⟨nx,len,hx,wx⟩,no⟩
    simp only [walk, hits, List.headD, tip, one] at wx hx no
    have inside := wx.2.1.resolve_right no
    have s : core (R.length+2) R [] X := ⟨nx,len,hx.2,trivial⟩
    refine ⟨nx, inside, reduce s inside (by simp; grind) (.inl rfl), ?_⟩
    simp only [nx.mem_erase_iff]
    grind
  · let Q (X : List Nat) := core (R.length+1) R [] X ∧ (y ∈ X ∨ x ∈ X)
    have tail : Tree 0 (2 * R.length + 1) Q :=
      pick (x := y) (y := x) next (.inl rfl) (by simp; grind) (by simp; grind)
        (fun _ q => q)
    apply restore (a := t.a) tail
    rintro X ⟨⟨nx,len,hx,wx⟩,yes⟩
    simp only [walk, hits, List.headD, tip, one] at wx hx yes
    have s : core (R.length+2) R [] X := ⟨nx,len,hx.2,trivial⟩
    refine ⟨nx, yes, reduce s yes (by simp; grind) (.inl rfl), ?_⟩
    simp only [nx.mem_erase_iff]
    grind

/-- The disjoint alternate edges already account for all remaining defectives. -/
theorem saturated (t : Triple) (R : Blocks) (P : List Nat) (l : Nat)
    (nd : (P ++ deck (t :: R)).Nodup) (len : P.length = 2*l+2) :
    Tree 0 (2 * R.length + 2 + l) (core (R.length+2+l) (t :: R) P) := by
  induction l generalizing P with
  | zero =>
    match P with
    | [y,x] => exact joined t R y x nd
    | [] | [_] | _ :: _ :: _ :: _ => simp at len
  | succ l ih =>
    match P with
    | [] | [_] => simp at len
    | y :: x :: P =>
      simp only [List.cons_append, List.nodup_cons, List.mem_cons] at nd
      simp only [List.length_cons] at len
      have next := ih P nd.2.2 (by omega)
      apply pick (x := x) (y := y) next (.inr (by simp)) nd.2.1 (by grind)
      rintro X ⟨nx,sz,hx,wx⟩
      simp only [walk, List.headD] at wx
      exact ⟨⟨nx,sz,hx,wx.2.2⟩, wx.1.symm⟩

end HHW.Budget.WidthSparse
