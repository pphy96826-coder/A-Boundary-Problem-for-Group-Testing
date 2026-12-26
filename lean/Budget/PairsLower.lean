import Budget.PairBase
import Budget.Formula

/-!
# Two-item pools without singletons

A positive answer on the first test lets us remove one item, one defective
and two levels, even when every physical query must still have two distinct
endpoints. Until a later query touches the pair, keep both orientations
available. At that query fix a tested endpoint defective. We may then skip
each test containing the fixed item and bijectively rename all other
labels. No known good item is used.
-/

namespace HHW.ExactPairs

open Lower (Touch Valid)
open Lower.Pair (turn turn_hit turn_outside turn_perm touch_cons cons_valid)

variable {n m h d a b : Nat} {P Q : List Nat → Prop}

namespace Reduce

/-- A test in the physical tree is either forced positive or simulated
    by another pair of distinct in-range items. -/
private theorem simulate {f : List Nat → List Nat} (t : Tree n h Q)
    (inj : ∀ X Y, P X → P Y → (f X).Perm (f Y) → X.Perm Y)
    (pull : ∀ i j, i < n → j < n → i ≠ j →
      (∀ X, P X → Touch [i,j] (f X)) ∨
      (∃ u v, u < m ∧ v < m ∧ u ≠ v ∧
        ∀ X, P X → (Touch [i,j] (f X) ↔ Touch [u,v] X)))
    (good : ∀ X, P X → Q (f X)) : Tree m h P := by
  suffices s : Tree m h (fun X => P X ∧ Q (f X)) from
    s.mono (fun X hx => ⟨hx, good X hx⟩)
  clear good
  induction t with
  | leaf one =>
    exact .leaf (fun X Y hx hy => inj X Y hx.1 hy.1 (one _ _ hx.2 hy.2))
  | ask i j hi hj ne _ _ no yes =>
    rcases pull i j hi hj ne with hit | ⟨u,v,hu,hv,uv,hp⟩
    · exact (yes.mono (fun X hx => ⟨hx.1, hx.2, hit X hx.1⟩)).lift (Nat.le_succ _)
    · exact .ask u v hu hv uv
        (no.mono (fun X hx => ⟨hx.1.1, hx.1.2, mt (hp X hx.1.1).mp hx.2⟩))
        (yes.mono (fun X hx => ⟨hx.1.1, hx.1.2, (hp X hx.1.1).mpr hx.2⟩))

private def swap (a b i : Nat) : Nat :=
  if i = a then b else if i = b then a else i

private theorem inv (a b i : Nat) : swap a b (swap a b i) = i := by
  unfold swap
  repeat first | omega | split

private theorem swap_ne {i j : Nat} (a b : Nat) (ne : i ≠ j) :
    swap a b i ≠ swap a b j := by
  intro e
  have eq := congrArg (swap a b) e
  rw [inv, inv] at eq
  exact ne eq

private theorem swap_lt {i : Nat} (ha : a < n+1) (hi : i < n+1) :
    swap a n i < n+1 := by
  unfold swap
  split <;> first | omega | (split <;> omega)

private theorem swap_touch (a b : Nat) (q X : List Nat) :
    Touch q (X.map (swap a b)) ↔ Touch (q.map (swap a b)) X := by
  constructor
  · rintro ⟨i, ix, iq⟩
    obtain ⟨j, jx, rfl⟩ := List.mem_map.mp ix
    exact ⟨j, jx, List.mem_map.mpr ⟨_, iq, inv ..⟩⟩
  · rintro ⟨i, ix, mi⟩
    obtain ⟨j, jq, rfl⟩ := List.mem_map.mp mi
    exact ⟨j, List.mem_map.mpr ⟨_, ix, inv ..⟩, jq⟩

/-- Move one tested endpoint to the last position. -/
private theorem normalize (ha : a < n+1) (hb : b < n+1) (ne : a ≠ b)
    (t : Tree (n+1) h (fun X => Valid (List.range (n+1)) (d+1) [] X ∧ Touch [a,b] X)) :
    ∃ c, c < n ∧ Tree (n+1) h (Valid (List.range (n+1)) (d+1) [[n,c]]) := by
  have sa : swap a n a = n := by simp [swap]
  have sb := swap_lt ha hb
  have diff := swap_ne a n ne
  refine ⟨swap a n b, by omega, ?_⟩
  apply simulate (f := fun X => X.map (swap a n)) t
  · intro X Y _ _ e
    simpa [List.map_map, Function.comp_def, inv] using e.map (swap a n)
  · intro i j hi hj ij
    exact .inr ⟨_, _, swap_lt ha hi, swap_lt ha hj, swap_ne a n ij,
      fun X _ => swap_touch a n [i,j] X⟩
  · rintro X ⟨nd, sub, len, pools⟩
    refine ⟨⟨List.pairwise_map.mpr (nd.imp fun e => swap_ne a n e),
      ?_, by simp [len], by simp⟩, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact List.mem_range.mpr (swap_lt ha (List.mem_range.mp (sub hj)))
    · rw [swap_touch]
      simpa only [List.map_cons,List.map_nil,sa] using
        (show Touch [swap a n a,swap a n b] X from by rw [sa]; exact pools _ (.head _))

private theorem fixed_last (t : Tree (n+1) h Q)
    (good : ∀ X, P X → Q (n :: X)) : Tree n h P := by
  refine simulate (f := (n :: ·)) t (fun _ _ _ _ e => e.cons_inv) ?_ good
  intro i j hi hj ne
  by_cases hit : n ∈ [i,j]
  · exact .inl (fun _ _ => touch_cons.mpr (.inl hit))
  have miss : n ≠ i ∧ n ≠ j := by simpa using hit
  exact .inr ⟨i,j,by omega,by omega,ne,fun _ _ => by simp [touch_cons, hit]⟩

private theorem fixed_other (lt : b < n) (t : Tree (n+1) h Q)
    (fresh : ∀ X, P X → n ∉ X) (good : ∀ X, P X → Q (turn n b X)) :
    Tree n h P := by
  refine simulate (f := turn n b) t
    (fun X Y hx hy => turn_perm (by omega) (fresh X hx) (fresh Y hy)) ?_ good
  intro i j hi hj ne
  by_cases hit : b ∈ [i,j]
  · exact .inl (fun _ _ => turn_hit hit)
  have miss : b ≠ i ∧ b ≠ j := by simpa using hit
  let r := fun x => if x = n then b else x
  have into : ∀ x, x < n+1 → r x < n := by
    intro x hx
    unfold r
    split <;> omega
  have diff : r i ≠ r j := by
    unfold r
    split <;> split <;> omega
  refine .inr ⟨r i, r j, into i hi, into j hj, diff, ?_⟩
  intro X hx
  have nx := fresh X hx
  have touch (x y : Nat) (Z : List Nat) : Touch [x,y] Z ↔ x ∈ Z ∨ y ∈ Z := by
    rw [Lower.Pair.cons_touch, Lower.Pair.cons_touch]; simp [Touch]
  rw [touch,touch]
  by_cases bx : b ∈ X <;> by_cases ix : i = n <;> by_cases jx : j = n <;>
    simp [turn,r,bx,ix,jx,nx,Ne.symm miss.1,Ne.symm miss.2, Nat.ne_of_gt lt]

private theorem compress (lt : b < n) (t : Tree (n+1) h Q)
    (nd : ∀ X, P X → X.Nodup) (fresh : ∀ X, P X → n ∉ X)
    (closed : Lower.Pair.Closed b P)
    (left : ∀ X, P X → Q (n :: X))
    (right : ∀ X, P X → Q (turn n b X)) : Tree n (h-1) P := by
  induction t generalizing P with
  | leaf one =>
    exact .leaf (fun X Y hx hy => (one _ _ (left X hx) (left Y hy)).cons_inv)
  | @ask k Q i j hi hj ne no yes ihno ihyes =>
    by_cases nq : n ∈ [i,j]
    · exact fixed_last yes (fun X hx => ⟨left X hx, touch_cons.mpr (.inl nq)⟩)
    by_cases bq : b ∈ [i,j]
    · exact fixed_other lt yes fresh (fun X hx => ⟨right X hx, turn_hit bq⟩)
    cases k with
    | zero =>
      have all : ∀ X, P X → b ∈ X := fun X hx =>
        Lower.Pair.last_query (by omega : n ≠ b) nq bq (fresh X hx)
          no.forget.forget yes.forget.forget (left X hx) (right X hx)
      exact .leaf (fun _ _ => Lower.Pair.closed_unique closed nd all)
    | succ k =>
      have miss : n ≠ i ∧ n ≠ j := by simpa using nq
      refine .ask i j (by omega) (by omega) ne ?_ ?_
      · exact ihno (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (Lower.Pair.closed_no closed [i,j])
          (fun X hx => ⟨left X hx.1, fun hit => (touch_cons.mp hit).elim nq hx.2⟩)
          (fun X hx => ⟨right X hx.1, mt (turn_outside nq bq).mp hx.2⟩)
      · exact ihyes (fun X hx => nd X hx.1) (fun X hx => fresh X hx.1)
          (Lower.Pair.closed_yes closed bq)
          (fun X hx => ⟨left X hx.1, touch_cons.mpr (.inr hx.2)⟩)
          (fun X hx => ⟨right X hx.1, (turn_outside nq bq).mpr hx.2⟩)

private theorem at_last (hd : d+1 < n+1) (lt : b < n)
    (t : Tree (n+1) h (Valid (List.range (n+1)) (d+1) [[n,b]])) :
    ∃ k, h = k+1 ∧ Solvable n d k := by
  obtain ⟨k, rfl, _⟩ := Budget.Contract.compressLast hd lt t.forget
  have sub : List.range n ⊆ List.range (n+1) := fun _ hi =>
    List.mem_range.mpr (Nat.lt_succ_of_lt (List.mem_range.mp hi))
  have fresh : ∀ X, Valid (List.range n) d [] X → n ∉ X :=
    fun _ hx nx => Nat.lt_irrefl _ (List.mem_range.mp (hx.2.1 nx))
  have left : ∀ X, Valid (List.range n) d [] X →
      Valid (List.range (n+1)) (d+1) [[n,b]] (n :: X) :=
    fun X hx => cons_valid hx (fresh X hx) sub (by simp) (.head _)
  refine ⟨k,rfl,compress lt t (fun _ hx => hx.1) fresh
    (Lower.Pair.valid_closed (by simp)) left ?_⟩
  intro X hx
  by_cases bx : b ∈ X
  · simpa [turn,bx] using left X hx
  · simp only [turn, if_neg bx]
    exact cons_valid hx bx sub (sub (List.mem_range.mpr lt)) (.tail _ (.head _))

end Reduce

/-- Unlike in the model allowing singletons, the two-test decrease
    is unconditional, even for trees longer than individual testing. -/
theorem positive_step (hd : d+1 < n+1) (s : Solvable (n+1) (d+1) h) :
    ∃ k, h = k+2 ∧ Solvable n d k := by
  cases s with
  | leaf one =>
    obtain ⟨_,e,_⟩ := Budget.compressFull hd (.leaf one : Budget.Tree 0 0 _)
    omega
  | ask a b ha hb ne _ yes =>
    obtain ⟨c,lt,t⟩ := Reduce.normalize ha hb ne yes
    obtain ⟨k,e,small⟩ := Reduce.at_last hd lt t
    exact ⟨k,by omega,small⟩

/-- Lower bound without truncation at the individual-testing height. -/
theorem lower (hd : 1 ≤ d) (hn : d < n) (s : Solvable n d h) :
    (n+3*d)/2-1 ≤ h := by
  induction d generalizing n h with
  | zero => omega
  | succ d ih =>
    by_cases base : d = 0
    · subst d
      have := ((Budget.last_one 0).exact_iff (by decide) hn).mp s.forget
      omega
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨k,rfl,r⟩ := positive_step hn s
      have := ih (by omega) (by omega) r
      omega

#print axioms positive_step
#print axioms lower
end HHW.ExactPairs
