import Budget.EqualReady

/-!
# Size and parity of the disjoint marks

The fixed parameters n and m bound the original total number of
defectives and the number of original marks. At most m sets may fail
the minimum size guaranteed by previous large tests. At small residual
counts we pair up long odd sets before reducing any set internally.
-/

namespace HHW.Budget.Equal

variable {d j k m n : Nat} {p q p' q' : List Nat} {R S : List (List Nat)}

def baseSize (n : Nat) := if n ≤ 8 then 2*n else 2*n-(n-1)/2

theorem base_min (hn : 2 ≤ n) : 4 ≤ baseSize n := by
  unfold baseSize
  split <;> omega

theorem base_long (hn : 2 ≤ n) (wide : 2*d ≤ n+1) : 2*d+2 ≤ baseSize n := by
  unfold baseSize
  split <;> omega

theorem query_size (hn : 2 ≤ n) (hd : 1 ≤ d) (le : d ≤ n) (score : 2*n+1 ≤ j) :
    baseSize n ≤ j-1-gamma d := by
  have bound := gamma_bound hd
  unfold baseSize
  split
  · rw [gamma_zero hd (by omega)]
    omega
  · omega

def tiny (k : Nat) (R : List (List Nat)) := R.countP fun p => p.length < k
def odds (R : List (List Nat)) := R.countP fun p => p.length%2 = 1

private theorem tiny_cons (k : Nat) (p : List Nat) (R : List (List Nat)) :
    tiny k (p::R) = tiny k R + if p.length < k then 1 else 0 := by
  simp only [tiny,List.countP_cons,decide_eq_true_eq]

private theorem odds_cons (p : List Nat) (R : List (List Nat)) :
    odds (p::R) = odds R + if p.length%2 = 1 then 1 else 0 := by
  simp only [odds,List.countP_cons,decide_eq_true_eq]

private theorem tiny_mono (le : j ≤ k) (R : List (List Nat)) : tiny j R ≤ tiny k R := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons p R ih =>
    rw [tiny_cons,tiny_cons]
    split <;> split <;> omega

private theorem find_long (more : tiny k R < odds R) :
    ∃ p ∈ R, k ≤ p.length ∧ p.length%2 = 1 := by
  induction R with
  | nil => simp [tiny,odds] at more
  | cons p R ih =>
    by_cases hit : k ≤ p.length ∧ p.length%2 = 1
    · exact ⟨p,List.mem_cons_self,hit⟩
    rw [tiny_cons,odds_cons] at more
    obtain ⟨q,hq,size⟩ := ih (by split at more <;> split at more <;> omega)
    exact ⟨q,.tail _ hq,size⟩

structure Shape (n m d : Nat) (R : List (List Nat)) : Prop where
  four : ∀ p ∈ R, 4 ≤ p.length
  supply : tiny (min (2*d+2) (baseSize n)) R ≤ m
  phase : 2*d < n → tiny (2*d+4) R ≤ m ∨ odds R ≤ m+1

theorem initial (lo : ∀ p ∈ R, 4 ≤ p.length) : Shape n R.length d R := by
  have small (k : Nat) : tiny k R ≤ R.length := by
    rw [tiny,List.countP_eq_length_filter]
    exact List.length_filter_le ..
  exact ⟨lo, small _,fun _ => .inl (small _)⟩

theorem Shape.perm (s : Shape n m d R) (e : R.Perm S) : Shape n m d S := by
  have sizes (k : Nat) : tiny k R = tiny k S := e.countP_eq _
  have parity : odds R = odds S := e.countP_eq _
  exact ⟨fun p hp => s.four p (e.symm.subset hp),by rw [←sizes]; exact s.supply,
    fun le => by rw [←sizes,←parity]; exact s.phase le⟩

theorem Shape.tail (s : Shape n m d (p::R)) : Shape n m d R := by
  refine ⟨fun q hq => s.four q (.tail _ hq),?_,?_⟩
  · have h := s.supply
    rw [tiny_cons] at h
    omega
  · intro le
    have h := s.phase le
    rw [tiny_cons,odds_cons] at h
    omega

theorem Shape.add (s : Shape n m d R) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (long : baseSize n ≤ p.length) : Shape n m (d-1) (p::R) := by
  refine ⟨?_,?_,?_⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | old
    · exact Nat.le_trans (base_min hn) long
    · exact s.four l old
  · rw [tiny_cons,if_neg (by omega)]
    exact Nat.le_trans (tiny_mono (by omega) _) s.supply
  · intro low
    have big := base_long hn (by omega : 2*d ≤ n+1)
    left
    rw [tiny_cons,if_neg (by omega)]
    exact Nat.le_trans (tiny_mono (by omega) _) s.supply

theorem Shape.shorten (s : Shape n m d (p::R)) (hd : 1 ≤ d)
    (long : 2*d+4 ≤ p.length) (length : q.length+2 = p.length)
    (phase : 2*d < n → odds (p::R) ≤ m+1) : Shape n m d (q::R) := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | old
    · omega
    · exact s.tail.four _ old
  · rw [tiny_cons,if_neg (by omega),Nat.add_zero]
    exact s.tail.supply
  · intro lt
    right
    have bound := phase lt
    rw [odds_cons] at bound ⊢
    rwa [show q.length%2 = p.length%2 by omega]

theorem Shape.cross (s : Shape n m d (p::q::R))
    (few : tiny (2*d+4) (p::q::R) ≤ m)
    (lp : 2*d+5 ≤ p.length) (lq : 2*d+5 ≤ q.length)
    (ap : p'.length+1 = p.length) (aq : q'.length+1 = q.length) :
    Shape n m d (p'::q'::R) := by
  have sm : tiny (2*d+4) R ≤ m := by
    rw [tiny_cons,tiny_cons] at few
    omega
  have same : tiny (2*d+4) (p'::q'::R) ≤ m := by
    rw [tiny_cons,tiny_cons,if_neg (by omega),if_neg (by omega)]
    omega
  refine ⟨?_,Nat.le_trans (tiny_mono (by omega) _) same,fun _ => .inl same⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | old
  · omega
  rcases List.mem_cons.mp old with rfl | prev
  · omega
  · exact s.tail.tail.four _ prev

theorem Shape.find_cross (s : Shape n m d R) (low : 2*d < n) (many : m+1 < odds R) :
    ∃ p q S, R.Perm (p::q::S) ∧ tiny (2*d+4) (p::q::S) ≤ m ∧
      2*d+5 ≤ p.length ∧ 2*d+5 ≤ q.length := by
  have few := (s.phase low).resolve_right (by omega)
  obtain ⟨p,hp,len,odd⟩ := find_long (k := 2*d+4) (R := R) (by omega)
  have e := List.perm_cons_erase hp
  have counts : tiny (2*d+4) R = tiny (2*d+4) (p::R.erase p) := e.countP_eq _
  have counto : odds R = odds (p::R.erase p) := e.countP_eq _
  rw [tiny_cons] at counts
  rw [odds_cons] at counto
  obtain ⟨q,hq,len',odd'⟩ :=
    find_long (k := 2*d+4) (R := R.erase p) (by split at counto <;> omega)
  have perm := e.trans ((List.perm_cons_erase hq).cons p)
  refine ⟨p,q,_,perm,?_,by omega,by omega⟩
  unfold tiny at few ⊢
  rwa [← perm.countP_eq]

theorem parity_sum (hi : ∀ p ∈ R, p.length ≤ 2*d+3) :
    R.flatten.length ≤ (2*d+2)*R.length + odds R := by
  induction R with
  | nil => simp [odds]
  | cons p R ih =>
    have len := hi p List.mem_cons_self
    have tail := ih (fun p hp => hi p (.tail _ hp))
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ,odds_cons]
    split <;> omega

end HHW.Budget.Equal
