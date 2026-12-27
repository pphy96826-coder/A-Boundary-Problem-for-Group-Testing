import Budget.EqualLower

/-!
# The first two layers of disjoint positive pools

The product of the pool sizes counts the configurations having just one
defective per pool. If there is one additional defective, the ratio of
the two counts is the number of free labels plus half the sum of the
pool sizes minus one per pool (inside the sum). We use integer identities
throughout, including for a temporary empty pool.
-/

namespace HHW.Budget.Equal.PlusFive

open HHW.Lower (Touch Valid avoid count count_step count_split binom)

variable {a b d h : Nat} {U V p : List Nat} {R : List (List Nat)}

def product : List (List Nat) → Nat
  | [] => 1
  | p :: R => p.length * product R

private theorem count_perm (perm : U.Perm V) :
    count U d R = count V d R := by
  induction R generalizing U V with
  | nil =>
    change binom U.length d = binom V.length d
    rw [perm.length_eq]
  | cons p R ih =>
    have base := ih perm
    have step := ih (show (avoid U p).Perm (avoid V p) from perm.filter _)
    have left := count_split U d R p
    have right := count_split V d R p
    omega

private theorem count_head (w : Family U R) (mem : a ∈ U) (free : a ∉ R.flatten) :
    count U (d+1) ((a::p)::R) =
      count (U.erase a) (d+1) (p::R) + count (U.erase a) d R := by
  have fl : R.filter (fun r => a ∉ r) = R := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact decide_eq_true (fun h => free (List.mem_flatten.mpr ⟨r,hr,h⟩))
  have eq : avoid (U.erase a) (a::p) = avoid (U.erase a) p := by
    apply List.filter_congr
    intro x hx
    have ne : x ≠ a := (w.unique.mem_erase_iff.mp hx).1
    simp [ne]
  have one := count_split (U.erase a) (d+1) R (a::p)
  have two := count_split (U.erase a) (d+1) R p
  rw [eq] at one
  rw [count_perm (List.perm_cons_erase mem),count_step]
  simp only [List.filter_cons,List.mem_cons_self,not_true_eq_false,decide_false,
    Bool.false_eq_true,if_false,fl]
  omega

private theorem count_empty (U : List Nat) (d : Nat) (R : List (List Nat)) :
    count U d ([] :: R) = 0 := by
  have h := count_split U d R []
  rw [show avoid U [] = U by simp [avoid]] at h
  omega

private theorem algebra {u v l w m x y p : Nat} (n : v+1 = u)
    (left : 2*x + (l+w+(m+1))*(l*p) = 2*v*(l*p))
    (right : 2*y + (w+m)*p = 2*v*p) :
    2*(x+y) + (l+1+w+(m+1))*((l+1)*p) = 2*u*((l+1)*p) := by
  subst u
  grind

/-- Exact counts at the minimum feasible number of defectives and one more. -/
theorem layers (w : Family U R) :
    count U R.length R = product R ∧
    2*count U (R.length+1) R + (R.flatten.length+R.length)*product R =
      2*U.length*product R := by
  induction R generalizing U with
  | nil =>
    have one (n : Nat) : binom n 1 = n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Lower.binom_succ n 0]; simp [ih]
    change binom U.length 0 = 1 ∧ 2*binom U.length 1 + (0+0)*1 = 2*U.length*1
    simp [one]
  | cons p R tail =>
    have nd := w.head
    have su := w.items List.mem_cons_self
    have fr : ∀ a ∈ p, a ∉ R.flatten := fun _ ha => w.fresh ha
    replace w := w.tail
    induction p generalizing U with
    | nil => simp [count_empty,product]
    | cons a p ih =>
      have mem := su List.mem_cons_self
      have free := fr a List.mem_cons_self
      have sub : p ⊆ U.erase a := by
        intro x hx
        apply w.unique.mem_erase_iff.mpr
        exact ⟨by rintro rfl; exact (List.nodup_cons.mp nd).1 hx,su (.tail _ hx)⟩
      obtain ⟨zero,one⟩ := ih (List.nodup_cons.mp nd).2 sub
        (fun x hx => fr _ (.tail _ hx)) (w.erase free)
      obtain ⟨low,high⟩ := tail (w.erase free)
      simp only [List.length_cons,List.flatten_cons,List.length_append,product] at zero one ⊢
      rw [count_head w mem free,count_head w mem free,zero,low,Nat.succ_mul]
      exact ⟨rfl,by
        rw [← Nat.succ_mul]
        exact algebra (List.perm_cons_erase mem).length_eq.symm one high⟩

private theorem bounds (small : ∀ p ∈ R, 3 ≤ p.length ∧ p.length ≤ 4) :
    0 < product R ∧ 2 ^ R.flatten.length ≤ product R * product R ∧
      3*R.length ≤ R.flatten.length ∧
      ((∃ p ∈ R, p.length = 4) → 3*R.length < R.flatten.length) := by
  induction R with
  | nil => simp [product]
  | cons p R ih =>
    obtain ⟨pos,sq,le,lt⟩ := ih (fun r hr => small r (.tail _ hr))
    obtain ⟨lo,hi⟩ := small p List.mem_cons_self
    have localSq : 2^p.length ≤ p.length*p.length := by
      rcases (by omega : p.length = 3 ∨ p.length = 4) with eq | eq <;>
        rw [eq] <;> decide
    rw [product,List.flatten_cons,List.length_append,List.length_cons,Nat.pow_add]
    refine ⟨Nat.mul_pos (by omega) pos,?_,by omega,?_⟩
    · rw [Nat.mul_mul_mul_comm]
      exact Nat.mul_le_mul localSq sq
    · rintro ⟨a,ha,eq⟩
      rcases List.mem_cons.mp ha with rfl | mem
      · omega
      · have := lt ⟨a,mem,eq⟩
        omega

/-- With no marked pairs left, even one four-set makes the information
bound strict. This conclusion does not impose a budget on the tests. -/
theorem count_obstruction (w : Family U R)
    (small : ∀ p ∈ R, 3 ≤ p.length ∧ p.length ≤ 4)
    (four : ∃ p ∈ R, p.length = 4) (space : R.flatten.length+8 ≤ U.length+R.length)
    (tall : 2*h ≤ R.flatten.length+6)
    (t : Lower.Solve h U (1+R.length) R) : False := by
  have cap := Lower.count_le w.unique t
  rw [Nat.add_comm 1] at cap
  obtain ⟨pos,sq,_,lt⟩ := bounds small
  have bigger := lt four
  have exactCount := (layers w).2
  have cmp := Nat.mul_lt_mul_of_pos_right
    (show R.flatten.length+R.length+16 < 2*U.length by omega) pos
  rw [Nat.add_mul] at cmp
  have lo : 8*product R < 2^h := by omega
  have high := Nat.mul_lt_mul_of_lt_of_lt lo lo
  rw [← Nat.pow_add,Nat.mul_mul_mul_comm] at high
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show h+h ≤ R.flatten.length+6 by omega)
  rw [Nat.pow_add 2 R.flatten.length 6,Nat.mul_comm _ (2^6)] at upper
  exact Nat.not_le_of_gt high (Nat.le_trans upper (Nat.mul_le_mul_left (8*8) sq))

/-- A pair costs one unit of height and only one active label to remove. -/
private theorem contract_pair {a c : Nat} (w : Family U ([a,c] :: R))
    (t : Solve b (h+1) U (1+([a,c] :: R).length) ([a,c] :: R)) :
    a ∈ U ∧ Family (U.erase a) R ∧ Solve b h (U.erase a) (1+R.length) R := by
  have ha : a ∈ U := w.items List.mem_cons_self List.mem_cons_self
  have hc : c ∈ U := w.items List.mem_cons_self (.tail _ List.mem_cons_self)
  have ne : a ≠ c := by
    rintro rfl
    exact (List.nodup_cons.mp w.head).1 List.mem_cons_self
  have fc := w.fresh (a := c) (.tail _ List.mem_cons_self)
  have fresh : ∀ X, Valid (U.erase a) (1+R.length) R X → a ∉ X :=
    fun _ hx m => w.unique.not_mem_erase (hx.2.1 m)
  have left : ∀ X, Valid (U.erase a) (1+R.length) R X →
      Valid U (1+R.length+1) ([a,c] :: R) (a :: X) :=
    fun X hx => Lower.Pair.cons_valid hx (fresh X hx) List.erase_subset ha List.mem_cons_self
  refine ⟨ha,w.tail.erase (w.fresh (a := a) List.mem_cons_self),?_⟩
  apply Contract.compress ne t (fun X hx => hx.1) fresh
    (Lower.Pair.valid_closed (fun q hq m => fc (List.mem_flatten.mpr ⟨q,hq,m⟩))) left
  intro X hx
  by_cases cx : c ∈ X
  · simp only [Lower.Pair.turn,if_pos cx]
    exact left X hx
  · simp only [Lower.Pair.turn,if_neg cx]
    exact Lower.Pair.cons_valid hx cx List.erase_subset hc (.tail _ List.mem_cons_self)

/-- Contract just the marked pairs, retaining every marked triple and
four-set for the strict counting obstruction. -/
theorem last_layer (w : Family U R) (small : ∀ p ∈ R, p.length ≤ 4)
    (four : ∃ p ∈ R, p.length = 4) (space : R.flatten.length+8 ≤ U.length+R.length)
    (tall : 2*h ≤ R.flatten.length+6) (t : Solve b h U (1+R.length) R) : False := by
  induction h generalizing U R with
  | zero =>
    have lower := (show Family R.flatten R from
      ⟨w.apart,w.apart,List.Subset.refl _,w.size⟩).card
    have bound := (w.compress (by omega) t).1
    obtain ⟨p,hp,_⟩ := four
    have := List.length_pos_of_mem hp
    omega
  | succ h ih =>
    by_cases pair : ∃ p ∈ R, p.length = 2
    · obtain ⟨p,hp,len⟩ := pair
      obtain ⟨a,c,rfl⟩ : ∃ a c, p = [a,c] := by
        match p with
        | [] | [_] | _ :: _ :: _ :: _ => simp at len
        | [a,c] => exact ⟨a,c,rfl⟩
      have perm := List.perm_cons_erase hp
      have size := perm.length_eq
      rw [List.length_cons] at size
      have sum := perm.flatten.length_eq
      simp only [List.flatten_cons,List.length_append,List.length_cons,List.length_nil] at sum
      have tree : Solve b (h+1) U (1+([a,c] :: R.erase [a,c]).length)
          ([a,c] :: R.erase [a,c]) := by
        apply t.mono
        rintro X ⟨nd,sub,lx,hit⟩
        exact ⟨nd,sub,lx.trans (congrArg (1+·) perm.length_eq.symm),
          fun q hq => hit q (perm.subset hq)⟩
      obtain ⟨ha,v,s⟩ := contract_pair (w.front hp) tree
      have u := (List.perm_cons_erase ha).length_eq
      rw [List.length_cons] at u
      apply ih v (fun q hq => small q (List.erase_subset hq)) _ (by omega) (by omega) s
      obtain ⟨q,hq,eq⟩ := four
      rcases List.mem_cons.mp (perm.subset hq) with rfl | mem
      · simp at eq
      · exact ⟨q,mem,eq⟩
    · apply count_obstruction w _ four space tall t.forget
      intro p hp
      have len := w.size p hp
      have ne : p.length ≠ 2 := fun eq => pair ⟨p,hp,eq⟩
      exact ⟨by omega,small p hp⟩

#print axioms layers
#print axioms count_obstruction
#print axioms last_layer

end HHW.Budget.Equal.PlusFive
