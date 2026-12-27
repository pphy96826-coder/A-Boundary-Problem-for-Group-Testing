import Budget.TimingWitness

/-!
# Timing and the exact price for pruned trees

The first positive branch in an existing certificate gives an
auxiliary seven-defective problem with a total allowance of nine.
Every subsequent construction adds only singleton and pair tests.
-/

namespace HHW.Budget.FirstNegative.Timing

open Lower (Valid Touch)
variable {n d h a cap : Nat} {f : Nat → Nat}

private theorem seed : Capped 4 9 25 7 21 := by
  have p : CappedTree 4 9 22
      (fun X => Valid (List.range 26) 8 [] X ∧ Touch [0,1,2] X) := by
    apply CappedTree.mono Nine.Narrow.c192
    rintro X ⟨⟨nd,sub,len,_⟩,hit⟩
    refine ⟨nd,?_,len,?_⟩
    · rw [show Nine.labels 26 67108863 = List.range 26 by decide]
      exact sub
    · intro q hq
      have e : q = [0,1,2] := by
        rw [show [7].map (Nine.labels 26) = [[0,1,2]] by decide] at hq
        exact List.mem_singleton.mp hq
      exact e.symm ▸ hit
  obtain ⟨k,eq,t⟩ := Capped.positive (n := 25) (d := 7) (q := [0,1,2])
    (by decide) (by decide) (by decide) (by decide) p
  exact t.lift (by omega)

private theorem eight (r : Nat) : Timed 4 10 (26+2*r) 8 (23+r) := by
  induction r with
  | zero => exact timed26
  | succ r ih =>
    have yes : Capped 4 9 (26+2*r+1) 7 (23+r-1) :=
      (Capped.extend (n := 26+2*r+1) (by decide) (by decide) (by decide)
        seed (by omega)).lift (by omega)
    rw [show 26+2*(r+1) = 26+2*r+2 by omega,
        show 23+(r+1) = 23+r-1+2 by omega]
    exact Timed.pair (by decide) (ih.lift (by omega)) (ClockTree.ofCapped yes)

private theorem band (hd : 9 ≤ d) (r : Nat) : Timed 4 10 (3*d+2*r) d (3*d+r-2) := by
  induction hd generalizing r with
  | refl =>
    induction r with
    | zero =>
      exact Timed.pair (n := 25) (d := 8) (h := 23) (by decide)
        (ClockTree.pair_only (by decide) (Budget.individual 0 25 9)) timed26
    | succ r ih =>
      rw [show 3*9+2*(r+1) = 3*9+2*r+2 by omega,
          show 3*9+(r+1)-2 = 23+(r+1)+2 by omega]
      apply Timed.pair (by decide) (ih.lift (by omega))
      rw [show 3*9+2*r+1 = 26+2*(r+1) by omega]
      exact eight (r+1)
  | @step d hd ih =>
    have bound : 9 ≤ d := hd
    induction r with
    | zero =>
      rw [show 3*(d+1)+2*0 = 3*d+1+2 by omega,
          show 3*d+1+2-2 = 3*d+1-2+2 by omega]
      exact Timed.pair (by decide)
        (ClockTree.pair_only (by decide)
          ((Budget.individual 0 (3*d+1) (d+1)).lift (by omega))) (ih 1)
    | succ r ir =>
      rw [show 3*(d+1)+2*(r+1) = 3*(d+1)+2*r+2 by omega,
          show 3*(d+1)+(r+1)-2 = 3*d+(r+2)-2+2 by omega]
      apply Timed.pair (by decide) (ir.lift (by omega))
      rw [show 3*(d+1)+2*r+1 = 3*d+2*(r+2) by omega]
      exact ih (r+2)

theorem timed_upper (range : Range n d) (size : 3*d ≤ n) (even : (n-d)%2=0) :
    Timed 4 10 n d (min (n-1) ((n+3*d)/2-1)-1) := by
  by_cases small : d < 9
  · unfold Range at range
    obtain ⟨rfl,rfl⟩ : n=26 ∧ d=8 := by omega
    exact timed26
  have t := band (d := d) (by omega) ((n-3*d)/2)
  rw [show 3*d+2*((n-3*d)/2) = n by omega] at t
  exact t.lift (by omega)

private theorem length_le_clock (w : List Bool) : w.length ≤ clock w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    cases b <;> simp only [List.length_cons,clock]
    · omega
    · split <;> omega

/-- The penultimate answer is negative on every full-length path. -/
theorem ninth {w : List Bool} (long : 2 ≤ w.length) (low : clock w ≤ w.length) :
    ∃ u b, w = u ++ [false,b] := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    rw [List.length_cons] at long low
    have bound := length_le_clock w
    by_cases two : 2 ≤ w.length
    · have rest : clock w ≤ w.length := by
        cases b <;> simp only [clock] at low
        · omega
        · split at low <;> omega
      obtain ⟨u,c,e⟩ := ih two rest
      exact ⟨b::u,c,by simp [e]⟩
    cases w with
    | nil => contradiction
    | cons c w =>
      simp at two
      subst w
      cases b with
      | false => exact ⟨[],c,rfl⟩
      | true => cases c <;> simp [clock] at low

private theorem price_append (fair : ∀ k, f k ≤ a) (u v : List Bool) :
    price a f (u ++ v) ≤ u.length * a + price a f v := by
  induction u with
  | nil => simp
  | cons b u ih =>
    have := fair ((u ++ v).count true)
    unfold price at ih ⊢
    cases b <;> simp only [List.cons_append,List.count_cons,List.length_cons,
      charges,Nat.add_mul,Nat.one_mul] <;>
      simp at * <;> omega

theorem price_small (fair : ∀ k, f k ≤ a) (w : List Bool) (low : clock w ≤ 10) :
    price a f w ≤ upper a f := by
  have len := length_le_clock w
  by_cases short : w.length ≤ 9
  · have bound := price_append fair w []
    have part := Nat.mul_le_mul_right a short
    simp [price,charges] at bound
    unfold price upper
    omega
  have size : w.length = 10 := by omega
  obtain ⟨u,c,rfl⟩ := ninth (w := w) (by omega) (by omega)
  have headSize : u.length = 8 := by simp at size; omega
  have part := price_append fair u [false,c]
  rw [headSize] at part
  apply Nat.le_trans part
  cases c <;> simp [upper,price,charges] <;> omega

/-- A single pruned tree attains the bound for all admissible prices. -/
theorem price_upper (range : Range n d) (size : 3*d ≤ n) (even : (n-d)%2=0) :
    ∃ u : ORTree n, u.Pruned (layer n d) ∧
      ∀ x, layer n d x → u.eval x = x ∧
        tests u x < min (n-1) ((n+3*d)/2-1) ∧ SamePath.width u x ≤ 4 ∧
        large u x ≤ 10 ∧
        ∀ (a : Nat) (f : Nat → Nat), (∀ k, f k ≤ a) →
          price a f (largeAnswers u x) ≤ upper a f := by
  obtain ⟨u,hi,width,pr,ok⟩ := (timed_upper range size even).exists_tree
  refine ⟨u,pr,?_⟩
  rintro x ⟨hx,hd⟩
  obtain ⟨eq,low⟩ := ok x hx hd
  have le := Nat.le_trans (length_le_clock _) low
  rw [(answer_counts u x).2] at le
  refine ⟨eq,?_,Nat.le_trans (path_width_le u x) width,le,fun _ _ fair => price_small fair _ low⟩
  have step := tests_le_height u x
  unfold Range at range
  omega

def feasible (n d cap a : Nat) (f : Nat → Nat) (limit : ORTree n → Prop) : Prop :=
  ∃ u : ORTree n, limit u ∧
    ∀ x, layer n d x → u.eval x = x ∧ tests u x < min (n-1) ((n+3*d)/2-1) ∧
      SamePath.width u x ≤ 4 ∧ price a f (largeAnswers u x) ≤ cap

/-- The exact restricted result, and the interval with forced tests. -/
theorem price_exact (check : LastEndpoint) (range : Range n d) (dn : d < n)
    (size : 3*d ≤ n) (even : (n-d)%2=0) (fair : ∀ k, f k ≤ a) :
    (feasible n d cap a f (fun u => u.Pruned (layer n d)) ↔ upper a f ≤ cap) ∧
    (feasible n d cap a f (fun u => ∀ x, layer n d x → large u x ≤ 10) ↔ upper a f ≤ cap) ∧
    (feasible n d cap a f (fun _ => True) → lower a f ≤ cap) ∧
    (upper a f ≤ cap → feasible n d cap a f (fun _ => True)) := by
  have low : ∀ u : ORTree n, (∀ x, layer n d x → u.eval x = x ∧
      tests u x < min (n-1) ((n+3*d)/2-1) ∧ SamePath.width u x ≤ 4 ∧
      price a f (largeAnswers u x) ≤ cap) →
      lower a f ≤ cap ∧ (restricted u d → upper a f ≤ cap) := by
    intro u ok
    apply price_lower (h := min (n-1) ((n+3*d)/2-1)-1) check range dn
      (by unfold Range at range; omega) u _ fair
    · exact fun x hx => (ok x hx).2.2.2
    · intro x hx
      obtain ⟨e,t,w,_⟩ := ok x hx
      exact ⟨e,by omega,w⟩
  obtain ⟨u,pr,ok⟩ := price_upper range size even
  have attain : ∀ L : ORTree n → Prop, L u → upper a f ≤ cap → feasible n d cap a f L := by
    intro L valid hi
    refine ⟨u,valid,?_⟩
    intro x hx
    obtain ⟨eq,ht,hw,_,fees⟩ := ok x hx
    exact ⟨eq,ht,hw,Nat.le_trans (fees _ _ fair) hi⟩
  refine ⟨⟨?_,attain _ pr⟩,⟨?_,attain _ (fun x hx => (ok x hx).2.2.2.1)⟩,?_,attain _ trivial⟩
  · rintro ⟨v,p,good⟩
    exact (low v good).2 (.inl p)
  · rintro ⟨v,p,good⟩
    exact (low v good).2 (.inr p)
  · rintro ⟨v,_,good⟩
    exact (low v good).1

/-- Even with padding, the price is sharp throughout this region. -/
theorem price_all (check : LastEndpoint) (range : Range n d) (dn : d < n)
    (size : 3*d ≤ n) (even : (n-d)%2=0) (fair : ∀ k, f k ≤ a)
    (moderate : 2*f 0 ≤ a + 2*f 1) :
    feasible n d cap a f (fun _ => True) ↔ upper a f ≤ cap := by
  obtain ⟨_,_,low,high⟩ := price_exact (cap := cap) check range dn size even fair
  rw [lower_eq_upper moderate] at low
  exact ⟨low,high⟩

end HHW.Budget.FirstNegative.Timing
