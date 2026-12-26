import Budget.EqualShape

/-!
# Accounting for the critical strategy

The initial number n of defectives and number m of marks are fixed.
The state has d excess defectives and l marks, with v active items,
w marked items and height h. The integer score j tracks how much
freedom remains to take a large pool. The slack s permits rounding.
-/

namespace HHW.Budget.Equal

variable {n m d v l w h j s k v' w' : Nat}

structure Level (n m d v l w h j s : Nat) : Prop where
  peak : d+l ≤ n
  score : v+l+3*d = 2*h+j
  slack : 2*h + total gamma d = w+d*(j+1)+s
  high : 2*n+1+m ≤ j
  spare : (d+1)*(2*n+2+m)+1 ≤ (d+1)*j+s

theorem Level.height (e : Level n m d v l w h j s) (hd : 1 ≤ d) : 2 ≤ h := by
  have g := total_bound d
  have cnt := e.peak
  have big := e.high
  have fin := e.slack
  have le := Nat.mul_le_mul_left d (by omega : 2*d+2 ≤ j+1)
  have sq : d*(2*d+2) = 2*(d*d)+2*d := by grind
  omega

theorem Level.minus (e : Level n m d v l w h j s) (hd : 1 ≤ d)
    (items : v'+2 = v) (marks : w'+2 = w) :
    Level n m d v' l w' (h-1) j s := by
  have ht := e.height hd
  obtain ⟨a,b,c,t,r⟩ := e
  exact ⟨a,by omega,by omega,t,r⟩

theorem Level.withdraw (e : Level n m d v (l+1) (k+w) h j s) (hd : 1 ≤ d)
    (items : v'+1 = v) (len : 2*d+4 ≤ k) :
    Level n m d v' l w (h-2) (j+2) (s+k-(2*d+4)) := by
  have ht := e.height hd
  obtain ⟨a,b,c,t,r⟩ := e
  have eq : d*(j+2+1) = d*(j+1)+2*d := by grind
  have eq' : (d+1)*(j+2) = (d+1)*j+2*d+2 := by grind
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem Level.margin (e : Level n m d v l w h j s) (hd : 1 ≤ d) :
    d*(2*n+2+m)+1 ≤ d*j+s := by
  by_cases low : j ≤ 2*n+2+m
  · have r := e.spare
    rw [Nat.succ_mul d, Nat.succ_mul d] at r
    omega
  have le := Nat.mul_le_mul_left d (by omega : 2*n+2+m+1 ≤ j)
  rw [Nat.mul_succ] at le
  omega

theorem Level.add (e : Level n m d v l w h j s) (hd : 1 ≤ d)
    (len : k + 1 + gamma d = j) :
    Level n m (d-1) v (l+1) (k+w) (h-1) j s := by
  have ht := e.height hd
  have ok := e.margin hd
  obtain ⟨a,b,c,t,r⟩ := e
  have ii : d-1+1=d := by omega
  have eq : d*(j+1) = (d-1)*(j+1)+j+1 := by
    rw [Nat.add_assoc,← Nat.succ_mul, Nat.succ_eq_add_one, ii]
  have sum : total gamma d = total gamma (d-1)+gamma d := by
    cases d with
    | zero => omega
    | succ d => rfl
  exact ⟨by omega,by omega,by omega,t,by rwa [ii]⟩

theorem Level.room (e : Level n m d v l w h j s) (hd : 1 ≤ d)
    (len : k+1+gamma d = j) (small : w ≤ (2*d+3)*l)
    (low : 2*d < n → w ≤ (2*d+2)*l+m+1) :
    2*w+k+need d ≤ v+3*l := by
  have margin := e.margin hd
  obtain ⟨peak,score,slack,_,_⟩ := e
  have eq := (need_eq hd).1
  have sum : total gamma d = total gamma (d-1)+gamma d := by
    cases d with
    | zero => omega
    | succ d => rfl
  rw [Nat.mul_succ] at slack
  have scale := Nat.mul_le_mul_left (2*d) peak
  rw [Nat.mul_add] at scale
  have split : d*(2*n+2+m) = 2*d*n+2*d+d*m := by grind
  rw [split] at margin
  by_cases lt : 2*d < n
  · have extra := Nat.mul_le_mul_right m hd
    rw [Nat.one_mul] at extra
    have bd := low lt
    rw [Nat.add_mul] at bd
    omega
  rw [Nat.add_mul] at small
  omega

theorem start (hd : 1 ≤ d) (size : d+m = n)
    (gate : w+2*n*(d+1)+m*d+3 ≤ v+total gamma d)
    (t : target v m d w (total gamma d) = h) :
    ∃ j s, Level n m d v m w h j s := by
  have enough := target_le.mp (Nat.le_of_eq t)
  have pos : 1 ≤ h := by
    apply Nat.le_of_not_gt
    intro hz
    have g := total_bound d
    have le := Nat.mul_le_mul_left d (by omega : d ≤ v+m+3*d+1)
    rw [show h=0 by omega, Nat.mul_zero] at enough
    omega
  have first : 2*(d+1)*(h-1) + total gamma d < w+d*(v+m+3*d+1) :=
    Nat.lt_of_not_ge fun le => by have := target_le.mpr le; omega
  have reduce : 2*(d+1)*h = 2*(d+1)*(h-1)+2*(d+1) := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,show h-1+1=h by omega]
  have count : (d+1)*(v+m+3*d)+w = w+d*(v+m+3*d+1)+v+m+2*d := by grind
  have high : 2*h+(2*n+1+m) ≤ v+m+3*d := by
    apply Nat.le_of_not_gt
    intro small
    have le := Nat.mul_le_mul_left (d+1) (by omega : v+m+3*d ≤ 2*h+(2*n+m))
    have expand : (d+1)*(2*h+(2*n+m)) = 2*(d+1)*h+2*n*(d+1)+m*d+m := by grind
    omega
  obtain ⟨j,score⟩ := Nat.exists_eq_add_of_le (by omega : 2*h ≤ v+m+3*d)
  have terms : d*(v+m+3*d+1) = d*(2*h)+d*(j+1) := by
    rw [score, Nat.add_assoc (2*h),Nat.mul_add]
  have height : 2*(d+1)*h = d*(2*h)+2*h := by grind
  obtain ⟨s,slack⟩ := Nat.exists_eq_add_of_le (by omega : w+d*(j+1) ≤ 2*h+total gamma d)
  refine ⟨j,s,Nat.le_of_eq size,score,slack,by omega,?_⟩
  have left : (d+1)*(2*n+2+m) = 2*n*(d+1)+m*d+m+2*d+2 := by grind
  rw [Nat.mul_succ] at slack
  rw [left,Nat.succ_mul d]
  omega

end HHW.Budget.Equal
