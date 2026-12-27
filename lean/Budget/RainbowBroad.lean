import Budget.RainbowNearEarly

/-! # Coincident support lines as the zero-slack case -/

namespace HHW.ExactPairs.Rainbow

variable {q p n d g h : Nat}

theorem Critical.no_broad (s : Critical n d h) (hd : 1 ≤ d) (hg : 1 ≤ g)
    (sz : n=d+g) (hq : 3 ≤ q) (hp : 2 ≤ p) (width : p+3 ≤ 2*q)
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2))
    (lcap : 2*h+(g-1)*(p*(p+1)) ≤ 2*(d*(p+2))) : False :=
  s.no_early_slack hd hg sz hq hp width (by omega) lcap

theorem no_broad (hd : 1 ≤ d) (hg : 1 ≤ g) (sz : n=d+g)
    (hq : 3 ≤ q) (hp : 2 ≤ p) (width : p+3 ≤ 2*q)
    (ecap : 2*h+g*(q*(q+1)) ≤ 2*((d-1)*(q+2)+(g+2)/2))
    (lcap : 2*h+(g-1)*(p*(p+1)) ≤ 2*(d*(p+2)))
    (s : Solvable n d h) : False :=
  no_early_slack hd hg sz hq hp width (by omega) lcap s

#print axioms no_broad

end HHW.ExactPairs.Rainbow
