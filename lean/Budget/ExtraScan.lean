import Budget.ExtraPair

/-!
# Resolving a union of prefixes

Each ordinary prefix needs at most two mixed tests with the
distinguished group. Internal pairs are taken from any ordinary
prefix of size at least three. The distinguished prefix remains
large enough to finish the last interaction.
-/

namespace HHW.Budget.Extra

open Equal
open Lower (Touch Valid)

abbrev Cuts := List (List Nat × List Nat)

def blocks : Cuts → List (List Nat)
  | [] => []
  | (p,t)::G => (p++t)::blocks G

def fronts : Cuts → List Nat
  | [] => []
  | (p,_)::G => p++fronts G

def backs : Cuts → List (List Nat)
  | [] => []
  | (_,t)::G => t::backs G

def reserve : Cuts → Nat
  | [] => 0
  | (p,_)::G => min 2 p.length+reserve G

def weight : Cuts → Nat
  | [] => 0
  | (p,_)::G => p.length+1+weight G

def layout (a b : List Nat) (G : Cuts) (S : List (List Nat)) :=
  (a++b)::(blocks G++S)

def offers (a : List Nat) (G : Cuts) := a++fronts G

def HasTails (l : Nat) (G : Cuts) := ∀ p ∈ backs G, p.length=l+1

def LowerSize (S : List (List Nat)) := ∀ p ∈ S, 4 ≤ p.length

def PrefixTree (U : List Nat) (h : Nat) (R : List (List Nat)) (Q : List Nat) :=
  Tree 0 h (fun X => Valid U R.length R X ∧ Touch Q X)

variable {l h x y : Nat} {U X a b p q t : List Nat} {S R : List (List Nat)} {G : Cuts}

theorem touch_append : Touch (p++q) X ↔ Touch p X ∨ Touch q X := by
  constructor
  · rintro ⟨i,ix,ip⟩
    rcases List.mem_append.mp ip with le | ri
    · exact .inl ⟨_,ix,le⟩
    · exact .inr ⟨_,ix,ri⟩
  · rintro (⟨i,ix,ip⟩|⟨i,ix,iq⟩)
    · exact ⟨i,ix,List.mem_append_left _ ip⟩
    · exact ⟨i,ix,List.mem_append_right _ iq⟩

theorem touch_internal (hit : Touch (a++((x::y::p)++q)) X) (miss : ¬Touch [x,y] X) :
    Touch (a++(p++q)) X := by
  have nx : x ∉ X := fun m => miss ⟨_,m,List.mem_cons_self⟩
  have ny : y ∉ X := fun m => miss ⟨_,m,.tail _ List.mem_cons_self⟩
  simpa only [List.cons_append,touch_append,Lower.Pair.cons_touch,nx,ny,false_or] using hit

theorem touch_cross (hit : Touch ((x::a)++((y::p)++q)) X) (miss : ¬Touch [x,y] X) :
    Touch (a++(p++q)) X := by
  have nx : x ∉ X := fun m => miss ⟨_,m,List.mem_cons_self⟩
  have ny : y ∉ X := fun m => miss ⟨_,m,.tail _ List.mem_cons_self⟩
  simpa only [List.cons_append,touch_append,Lower.Pair.cons_touch,nx,ny,false_or] using hit

theorem tails_lo (size : 4 ≤ l) (tails : HasTails l G) (lo : LowerSize S) :
    LowerSize (blocks G++S) := by
  induction G with
  | nil => exact lo
  | cons c G ih =>
    obtain ⟨p,t⟩ := c
    have len : t.length=l+1 := tails t List.mem_cons_self
    have rem := ih (fun q hq => tails q (.tail _ hq))
    intro r hr
    rcases List.mem_cons.mp hr with rfl | old
    · rw [List.length_append]
      omega
    exact rem r old

theorem last_prefix (w : Family U ((a++b)::S)) (lo : LowerSize S)
    (long : 4 ≤ a.length) (room : ((a++b)::S).flatten.length ≤ 2*h+b.length) :
    PrefixTree U h ((a++b)::S) a := by
  have sub : a.Sublist (a++b) := by simp
  have taken := w.shorter sub (by omega)
  have enough : LowerSize (a::S) := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · exact long
    exact lo p old
  have u := sharp_finish (b := 0) taken enough
  have cap : ((a::S).flatten.length+1)/2 ≤ h := by
    simp only [List.flatten_cons,List.length_append] at room ⊢
    omega
  exact Tree.mono (Tree.lift u cap) (fun _ hx => addValid (tailValid hx.1) hx.2)

theorem prefix_tree (size : 4 ≤ l) (tails : HasTails l G) (lo : LowerSize S)
    (len : b.length=l) (long : reserve G+5 ≤ a.length)
    (w : Family U (layout a b G S))
    (room : (layout a b G S).flatten.length ≤ 2*h+l) :
    PrefixTree U h (layout a b G S) (offers a G) := by
  induction eq : weight G using Nat.strongRecOn generalizing G a h S with
  | ind z ih =>
    cases G with
    | nil =>
      rw [offers,fronts,List.append_nil]
      exact last_prefix w lo (by rw [reserve] at long; omega) (by rwa [len])
    | cons c G =>
      obtain ⟨p,t⟩ := c
      have tail : HasTails l G := fun r hr => tails r (.tail _ hr)
      have lt : t.length=l+1 := tails t List.mem_cons_self
      have lower := tails_lo size tail lo
      rw [reserve] at long
      rw [weight] at eq
      cases p with
      | nil =>
        have perm : (layout a b (([],t)::G) S).Perm (layout a b G (t::S)) :=
          List.perm_middle.symm.cons _
        have enough : LowerSize (t::S) := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | old
          · omega
          exact lo _ old
        have next := ih (weight G) (by omega) tail enough (h := h) (a := a)
          (by omega) (w.perm perm) (by rwa [←perm.flatten.length_eq]) rfl
        apply Tree.mono next
        intro X hx
        rw [perm.length_eq] at hx
        exact ⟨reorder hx.1 perm,hx.2⟩
      | cons x p =>
        simp only [layout,blocks,List.cons_append,List.flatten_cons,List.length_append,
          List.length_cons] at room
        rw [List.length_cons] at long eq
        by_cases short : p.length ≤ 1
        · obtain ⟨y,z',a,rfl⟩ : ∃ y z a', a=y::z::a' := by
            match a with
            | y::z::a => exact ⟨_,_,_,rfl⟩
            | [] | [_] => simp at long
          rw [List.length_cons,List.length_cons] at long room
          have wf : Family U ((y::z'::(a++b))::(x::(p++t))::(blocks G++S)) := w
          have w' := lose_one wf (by rw [List.length_cons,List.length_append]; omega)
          have ws : Family U ((x::(p++t))::(z'::(a++b))::(blocks G++S)) := w'.perm (.swap _ _ _)
          have wc : Family U (layout (z'::a) b ((p,t)::G) S) :=
            (lose_one ws (by rw [List.length_append]; omega)).perm (.swap _ _ _)
          have nt : HasTails l ((p,t)::G) := tails
          have next := ih (weight ((p,t)::G)) (by rw [weight]; omega) nt lo
            (a := z'::a) (h := h-1) (by rw [reserve,List.length_cons]; omega) wc
            (by simp only [layout,blocks,List.cons_append,List.flatten_cons,List.length_append,
              List.length_cons]; omega) rfl
          have pos := mixed (h := h-1) wf lower size
            (by simp only [List.length_cons,List.length_append]; omega)
            (by simp only [List.length_cons,List.length_append]; omega)
            (by simp only [List.flatten_cons,List.length_append,List.length_cons]; omega)
          rw [show h=h-1+1 by omega]
          apply ask_small [y,x] (by simp)
          · apply Tree.mono next
            rintro X ⟨⟨hx,hit⟩,miss⟩
            have nx : x ∉ X := fun m => miss ⟨_,m,.tail _ List.mem_cons_self⟩
            have ny : y ∉ X := fun m => miss ⟨_,m,List.mem_cons_self⟩
            exact ⟨swap (miss_one (swap (miss_one hx ny)) nx),touch_cross hit miss⟩
          exact Tree.mono pos (fun _ hx => ⟨hx.1.1,hx.2⟩)
        obtain ⟨y,p,rfl⟩ : ∃ y r, p=y::r := by
          cases p with
          | nil => simp at short
          | cons y p => exact ⟨_,_,rfl⟩
        rw [List.length_cons] at long room eq short
        have wf : Family U ((a++b)::(x::y::(p++t))::(blocks G++S)) := w
        have ws : Family U ((x::y::(p++t))::(a++b)::(blocks G++S)) := wf.perm (.swap _ _ _)
        have wc : Family U (layout a b ((p,t)::G) S) :=
          (lose_two ws (by rw [List.length_append]; omega)).perm (.swap _ _ _)
        have nt : HasTails l ((p,t)::G) := tails
        have next := ih (weight ((p,t)::G)) (by rw [weight]; omega) nt lo
          (a := a) (h := h-1) (by rw [reserve]; omega) wc
          (by simp only [layout,blocks,List.cons_append,List.flatten_cons,List.length_append]; omega) rfl
        have other : LowerSize ((a++b)::(blocks G++S)) := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | old
          · rw [List.length_append]
            omega
          exact lower _ old
        have pos := final_pair (h := h-1) ws (by simp [List.cons_subset] : [x,y] ⊆ x::y::(p++t))
          other (by simp only [List.flatten_cons,List.length_append]; omega)
        rw [show h=h-1+1 by omega]
        apply ask_small [x,y] (by simp)
        · apply Tree.mono next
          rintro X ⟨⟨hx,hit⟩,miss⟩
          exact ⟨swap (miss_two (swap hx) miss),touch_internal hit miss⟩
        exact Tree.mono pos (fun _ hx => ⟨swap hx.1.1,hx.2⟩)

end HHW.Budget.Extra
