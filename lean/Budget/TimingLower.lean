import Budget.LastPair

/-!
# Additive lower bounds with and without forced tests

The price of a negative large answer can depend on the number of
positive large answers after it. Pruning preserves a subsequence,
but need not preserve the price.
-/

namespace HHW.Budget.FirstNegative.Timing

variable {n d h : Nat} {P : List Bool → Prop} {x : List Bool}

private theorem sink (u : ORTree n) (pr : u.Pruned P) (member : ∃ x, P x) :
    ∃ y, P y ∧ (largeAnswers u y).count true = 0 := by
  induction u generalizing P with
  | leaf =>
    obtain ⟨y,hy⟩ := member
    exact ⟨y,hy,rfl⟩
  | ask p no yes ih _ =>
    obtain ⟨neg,_,pn,_⟩ := pr
    obtain ⟨y,⟨hy,e⟩,zero⟩ := ih pn neg
    refine ⟨y,hy,?_⟩
    by_cases a : 3 ≤ p.items.count true <;> simp [largeAnswers,e,a,zero]

private theorem peel {w a : List Bool} {c : Bool}
    (inc : (w ++ [true]).Sublist (c :: a)) :
    w = [] ∧ c = true ∨ ∃ r, (r ++ [true]).Sublist a ∧
      ∀ b : List Bool, (r ++ [false]).Sublist b → (w ++ [false]).Sublist (c :: b) := by
  rcases List.sublist_cons_iff.mp inc with h | ⟨r,eq,t⟩
  · exact .inr ⟨w,h,fun _ sub => sub.cons c⟩
  cases w with
  | nil =>
    simp at eq
    exact .inl ⟨rfl,eq.1⟩
  | cons z w =>
    simp at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact .inr ⟨w,t,fun _ sub => sub.cons_cons z⟩

/-- Change the final displayed positive to a negative, then follow
    negative branches. The positive count strictly decreases. -/
private theorem flip (u : ORTree n) (pr : u.Pruned P) (hx : P x) (w : List Bool)
    (hit : (w ++ [true]).Sublist (largeAnswers u x)) :
    ∃ y, P y ∧ (w ++ [false]).Sublist (largeAnswers u y) ∧
      (largeAnswers u y).count true < (largeAnswers u x).count true := by
  induction u generalizing P w with
  | leaf =>
    have := hit.length_le
    simp [largeAnswers] at this
  | ask p no yes hn hy =>
    obtain ⟨neg,_,pn,py⟩ := pr
    cases e : poolOr p.items x with
    | false =>
      by_cases big : 3 ≤ p.items.count true
      · simp [largeAnswers,e,big] at hit
        rcases peel hit with ⟨_,bad⟩ | ⟨r,tail,keep⟩
        · contradiction
        obtain ⟨y,⟨mem,ans⟩,sub,less⟩ := hn pn ⟨hx,e⟩ r tail
        refine ⟨y,mem,?_,?_⟩
        · simpa [largeAnswers,ans,big] using keep _ sub
        · simpa [largeAnswers,e,ans,big] using less
      · simp [largeAnswers,e,big] at hit
        obtain ⟨y,⟨mem,ans⟩,sub,less⟩ := hn pn ⟨hx,e⟩ w hit
        exact ⟨y,mem,by simpa [largeAnswers,ans,big] using sub,
          by simpa [largeAnswers,e,ans,big] using less⟩
    | true =>
      by_cases big : 3 ≤ p.items.count true
      · simp [largeAnswers,e,big] at hit
        rcases peel hit with ⟨rfl,_⟩ | ⟨r,tail,keep⟩
        · obtain ⟨y,⟨mem,ans⟩,zero⟩ := sink no pn neg
          refine ⟨y,mem,?_,?_⟩
          · simp [largeAnswers,ans,big]
          · simp [largeAnswers,ans,e,big,zero]
        obtain ⟨y,⟨mem,ans⟩,sub,less⟩ := hy py ⟨hx,e⟩ r tail
        refine ⟨y,mem,?_,?_⟩
        · simpa [largeAnswers,ans,big] using keep _ sub
        · simpa [largeAnswers,e,ans,big] using less
      · simp [largeAnswers,e,big] at hit
        obtain ⟨y,⟨mem,ans⟩,sub,less⟩ := hy py ⟨hx,e⟩ w hit
        exact ⟨y,mem,by simpa [largeAnswers,ans,big] using sub,
          by simpa [largeAnswers,e,ans,big] using less⟩

private def below (v u : ORTree n) (x : List Bool) : Prop :=
  v.eval x = u.eval x ∧ tests v x ≤ tests u x ∧ SamePath.width v x ≤ SamePath.width u x ∧
    (largeAnswers v x).Sublist (largeAnswers u x)

private theorem pruning (u : ORTree n) (Q : List Bool → Prop) :
    ∃ v : ORTree n, v.Pruned Q ∧ ∀ x, Q x → below v u x := by
  classical
  induction u generalizing Q with
  | leaf a l =>
    exact ⟨.leaf a l, trivial, fun _ _ => ⟨rfl, Nat.le_refl _, Nat.le_refl _, .refl _⟩⟩
  | ask p no yes hn hy =>
    obtain ⟨u,pu,subu⟩ := hn (fun x => Q x ∧ poolOr p.items x = false)
    obtain ⟨v,pv,subv⟩ := hy (fun x => Q x ∧ poolOr p.items x = true)
    by_cases n0 : ∃ x, Q x ∧ poolOr p.items x = false
    · by_cases y0 : ∃ x, Q x ∧ poolOr p.items x = true
      · refine ⟨.ask p u v, ⟨n0,y0,pu,pv⟩, ?_⟩
        intro x hx
        cases eq : poolOr p.items x with
        | false =>
          obtain ⟨e,a,b,sub⟩ := subu x ⟨hx,eq⟩
          by_cases big : 3 ≤ p.items.count true <;>
            simp [below, ORTree.eval, tests, SamePath.width, largeAnswers, eq, e, big, sub] <;> omega
        | true =>
          obtain ⟨e,a,b,sub⟩ := subv x ⟨hx,eq⟩
          by_cases big : 3 ≤ p.items.count true <;>
            simp [below, ORTree.eval, tests, SamePath.width, largeAnswers, eq, e, big, sub] <;> omega
      · have eq : ∀ x, Q x → poolOr p.items x = false := by
          intro x hx
          cases e : poolOr p.items x
          · rfl
          · exact False.elim (y0 ⟨x,hx,e⟩)
        have exactQ : (fun x => Q x ∧ poolOr p.items x = false) = Q :=
          funext (fun x => propext ⟨And.left,fun hx => ⟨hx,eq x hx⟩⟩)
        refine ⟨u,exactQ ▸ pu,?_⟩
        intro x hx
        obtain ⟨e,a,b,sub⟩ := subu x ⟨hx,eq x hx⟩
        by_cases big : 3 ≤ p.items.count true <;>
          simp [below, ORTree.eval, tests, SamePath.width, largeAnswers, eq x hx, e, big,
            sub, sub.cons false] <;> omega
    · have eq : ∀ x, Q x → poolOr p.items x = true := by
        intro x hx
        cases e : poolOr p.items x
        · exact False.elim (n0 ⟨x,hx,e⟩)
        · rfl
      have exactQ : (fun x => Q x ∧ poolOr p.items x = true) = Q :=
        funext (fun x => propext ⟨And.left,fun hx => ⟨hx,eq x hx⟩⟩)
      refine ⟨v,exactQ ▸ pv,?_⟩
      intro x hx
      obtain ⟨e,a,b,sub⟩ := subv x ⟨hx,eq x hx⟩
      by_cases big : 3 ≤ p.items.count true <;>
        simp [below, ORTree.eval, tests, SamePath.width, largeAnswers, eq x hx, e, big,
          sub, sub.cons true] <;> omega

def layer (n d : Nat) (x : List Bool) := x.length = n ∧ x.count true = d

/-- Sufficient conditions for seeing two trailing negatives without
    a later positive. The second condition allows forced outcomes. -/
def restricted (u : ORTree n) (d : Nat) :=
  u.Pruned (layer n d) ∨ ∀ x, layer n d x → large u x ≤ 10

def second : List Bool := List.replicate 8 true ++ [false,false]

theorem second_input (check : LastEndpoint) (range : Range n d) (dn : d < n)
    (short : h < min (n-1) ((n+3*d)/2-1)) (u : ORTree n)
    (ok : ∀ x, layer n d x →
      u.eval x = x ∧ tests u x ≤ h ∧ SamePath.width u x ≤ 4)
    (few : ∀ x, layer n d x → positives 3 u x ≤ 9) :
    ∃ y, layer n d y ∧ second.Sublist (largeAnswers u y) ∧
      (restricted u d → (largeAnswers u y).count true = 8) := by
  classical
  obtain ⟨v,pr,sub,eq⟩ : ∃ v : ORTree n,
      v.Pruned (layer n d) ∧ (∀ x, layer n d x → below v u x) ∧
      (u.Pruned (layer n d) → v = u) := by
    by_cases p : u.Pruned (layer n d)
    · exact ⟨u,p,fun _ _ => ⟨rfl,Nat.le_refl _,Nat.le_refl _,.refl _⟩,fun _ => rfl⟩
    obtain ⟨v,pr,sub⟩ := pruning u (layer n d)
    exact ⟨v,pr,sub,fun e => False.elim (p e)⟩
  have good : ∀ x, x.length = n → x.count true = d →
      v.eval x = x ∧ tests v x ≤ h ∧ SamePath.width v x ≤ 4 := by
    intro x hn hd
    obtain ⟨a,b,c,_⟩ := sub x ⟨hn,hd⟩
    obtain ⟨e,j,k⟩ := ok x ⟨hn,hd⟩
    exact ⟨a.trans e,Nat.le_trans b j,Nat.le_trans c k⟩
  obtain ⟨x,hx,dx,hit⟩ := ten_or_pattern check range dn short v good
  have low := (sub x ⟨hx,dx⟩).2.2.2.count_le true
  rw [(answer_counts u x).1,(answer_counts v x).1] at low
  have limit := few x ⟨hx,dx⟩
  obtain ⟨y,mem,word,lt⟩ := flip v pr (x := x) ⟨hx,dx⟩
    (List.replicate 8 true ++ [false]) (hit.resolve_left (by omega))
  have mid : second.Sublist (largeAnswers v y) := word
  have out := mid.trans (sub y mem).2.2.2
  refine ⟨y,mem,out,?_⟩
  rintro (pure | capped)
  · have le := mid.count_le true
    rw [(answer_counts v x).1] at lt
    have base : second.count true = 8 := rfl
    rw [← eq pure]
    omega
  · have le := out.length_le
    have len := (answer_counts u y).2
    have cap := capped _ mem
    have base : second.length = 10 := rfl
    rw [← out.eq_of_length (by omega)]
    rfl

end HHW.Budget.FirstNegative.Timing
