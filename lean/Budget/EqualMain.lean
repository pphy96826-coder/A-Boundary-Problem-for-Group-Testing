import Budget.EqualLevel

/-!
# The critical strategy

Before asking a large test, pair sufficiently long odd marks when
necessary and then shorten long marks internally. A negative large
test starts a separate scan strategy. A positive large test becomes
one additional mark at unchanged score and slack.
-/

namespace HHW.Budget.Equal

open Lower (Touch Valid avoid)

variable {a c d h n m j s v : Nat} {U X p q : List Nat} {R S : List (List Nat)}

def Success (n m h : Nat) : Prop :=
  ∀ {U : List Nat} {R : List (List Nat)} {d j s : Nat}, Family U R → Shape n m d R →
    Level n m d U.length R.length R.flatten.length h j s → Solve d h U (d+R.length) R

def Prior (n m h : Nat) : Prop := ∀ k, k < h → Success n m k

theorem Level.perm (e : Level n m d v R.length R.flatten.length h j s) (perm : R.Perm S) :
    Level n m d v S.length S.flatten.length h j s := by
  rwa [←perm.length_eq,←perm.flatten.length_eq]

private theorem missing (w : Family U ((a::p)::R)) : a ∉ (p::R).flatten := by
  have nd := w.apart
  rw [List.flatten_cons,List.cons_append,List.nodup_cons] at nd
  exact nd.1

private theorem cross_family (w : Family U ((a::p)::(c::q)::R))
    (lp : 2 ≤ p.length) (lq : 2 ≤ q.length) :
    Family (avoid U [a,c]) (p::q::R) := by
  have wp : Family U (p::(c::q)::R) := w.shorter (.cons a (.refl _)) lp
  have qc : Family U ((c::q)::p::R) := wp.perm (.swap _ _ _)
  have swap : Family U ((c::q)::(a::p)::R) := w.perm (.swap _ _ _)
  have pa : Family U ((a::p)::q::R) := (swap.shorter (.cons c (.refl _)) lq).perm (.swap _ _ _)
  apply (pa.shorter (.cons a (.refl _)) lp).negative
  rintro ⟨i,ir,iq⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at iq
  rcases iq with rfl | rfl
  · exact missing pa ir
  · exact missing qc ((List.Perm.swap q p R).flatten.subset ir)

private theorem cross_valid (hx : Valid U d ((a::p)::(c::q)::R) X) (miss : ¬ Touch [a,c] X) :
    Valid (avoid U [a,c]) d (p::q::R) X := by
  have ax : a ∉ X := fun m => miss ⟨_,m,List.mem_cons_self⟩
  have cx : c ∉ X := fun m => miss ⟨_,m,.tail _ List.mem_cons_self⟩
  apply noValid _ miss
  apply addValid _ ((Lower.Pair.cons_touch.mp (headValid hx)).resolve_left ax)
  apply addValid (tailValid (tailValid hx))
  exact (Lower.Pair.cons_touch.mp (headValid (tailValid hx))).resolve_left cx

private theorem resolved (ih : Prior n m h) (hd : 1 ≤ d)
    (w : Family U (p::R)) (sh : Shape n m d (p::R))
    (e : Level n m d U.length (p::R).length (p::R).flatten.length h j s)
    (long : 2*d+4 ≤ p.length) (mem : a ∈ p) :
    Solve d (h-2) (U.erase a) (d+R.length) R := by
  have ht := e.height hd
  have ap := w.items List.mem_cons_self mem
  have rem : (U.erase a).length+1 = U.length := by
    rw [List.length_erase_of_mem ap]
    have := List.length_pos_of_mem ap
    omega
  rw [List.length_cons,List.flatten_cons,List.length_append] at e
  exact ih (h-2) (by omega) (w.erase_front mem) sh.tail (e.withdraw hd rem long)

private theorem cross_test (ih : Prior n m h) (hd : 1 ≤ d)
    (w : Family U ((a::p)::(c::q)::R)) (sh : Shape n m d ((a::p)::(c::q)::R))
    (e : Level n m d U.length ((a::p)::(c::q)::R).length
      ((a::p)::(c::q)::R).flatten.length h j s)
    (few : tiny (2*d+4) ((a::p)::(c::q)::R) ≤ m)
    (lp : 2*d+5 ≤ (a::p).length) (lq : 2*d+5 ≤ (c::q).length) :
    Solve d h U (d+((a::p)::(c::q)::R).length) ((a::p)::(c::q)::R) := by
  have ht := e.height hd
  rw [show h=h-1+1 by omega]
  apply ask_small [a,c] (by simp)
  · have ap : a ∈ U := w.items List.mem_cons_self List.mem_cons_self
    have cq : c ∈ U := w.tail.items List.mem_cons_self List.mem_cons_self
    have ne : a ≠ c := by
      rintro rfl
      exact w.fresh List.mem_cons_self (List.mem_flatten.mpr
        ⟨_,List.mem_cons_self,List.mem_cons_self⟩)
    have rem := avoid_len w.unique (by simp [ne] : [a,c].Nodup)
      (by simp [List.cons_subset,ap,cq])
    have wt := cross_family w (by simp at lp; omega) (by simp at lq; omega)
    have st := sh.cross (p' := p) (q' := q) few lp lq rfl rfl
    have et := e.minus (w' := (p::q::R).flatten.length) hd rem
      (by simp only [List.flatten_cons,List.length_append,List.length_cons]; omega)
    have child := ih (h-1) (by omega) wt st et
    exact Tree.mono child (fun _ hx => cross_valid hx.1 hx.2)
  · rw [show h-1=h-2+1 by omega]
    apply ask_small [a] (by simp)
    · have sw : ((a::p)::(c::q)::R).Perm ((c::q)::(a::p)::R) := .swap _ _ _
      have wc := w.perm sw
      have t := resolved ih hd wc (sh.perm sw) (e.perm sw) (by omega) List.mem_cons_self
      apply Tree.mono (fixed wc.unique (wc.fresh List.mem_cons_self) t)
      rintro X ⟨⟨hx,hit⟩,miss⟩
      have ax : a ∉ X := fun m => miss ⟨_,m,List.mem_cons_self⟩
      have cx : c ∈ X := by
        obtain ⟨i,ix,iq⟩ := hit
        rcases List.mem_cons.mp iq with rfl | iq
        · exact False.elim (ax ix)
        · exact (List.mem_singleton.mp iq) ▸ ix
      exact ⟨addValid (tailValid (tailValid hx)) (headValid hx),cx⟩
    · have t := resolved ih hd w sh e (by omega) List.mem_cons_self
      apply Tree.mono (fixed w.unique (w.fresh List.mem_cons_self) t)
      rintro X ⟨⟨hx,_⟩,i,ix,iq⟩
      exact ⟨tailValid hx,(List.mem_singleton.mp iq) ▸ ix⟩

private theorem internal_test (ih : Prior n m h) (hd : 1 ≤ d)
    (w : Family U ((a::c::p)::R)) (sh : Shape n m d ((a::c::p)::R))
    (e : Level n m d U.length ((a::c::p)::R).length ((a::c::p)::R).flatten.length h j s)
    (long : 2*d+4 ≤ (a::c::p).length)
    (phase : 2*d < n → odds ((a::c::p)::R) ≤ m+1) :
    Solve d h U (d+((a::c::p)::R).length) ((a::c::p)::R) := by
  have ht := e.height hd
  rw [show h=h-1+1 by omega]
  apply ask_small [a,c] (by simp)
  · have sub : [a,c] ⊆ a::c::p := by simp [List.cons_subset]
    have nq : [a,c].Nodup := w.head.sublist (.cons_cons a (.cons_cons c (List.nil_sublist _)))
    have rem := avoid_len w.unique nq (sub.trans (w.items List.mem_cons_self))
    have wt := w.lose_two (by simp at long; omega)
    have st := sh.shorten (q := p) hd long rfl phase
    have et := e.minus (w' := (p::R).flatten.length) hd rem
      (by simp only [List.flatten_cons,List.length_append,List.length_cons]; omega)
    have child := ih (h-1) (by omega) wt st et
    exact Tree.mono child (fun _ hx => miss_head hx.1 hx.2)
  · have t := resolved ih hd w sh e long List.mem_cons_self
    rw [show h-1=h-2+1 by omega]
    apply Tree.mono (pair w.unique (w.fresh List.mem_cons_self)
      (w.fresh (.tail _ List.mem_cons_self)) t)
    exact fun _ hx => addValid (tailValid hx.1) hx.2

private theorem large_test (hn : 2 ≤ n) (prev : Below n) (ih : Prior n m h) (hd : 1 ≤ d)
    (w : Family U R) (sh : Shape n m d R)
    (e : Level n m d U.length R.length R.flatten.length h j s)
    (hi : ∀ p ∈ R, p.length ≤ 2*d+3) (phase : 2*d < n → odds R ≤ m+1) :
    Solve d h U (d+R.length) R := by
  have ht := e.height hd
  have score := e.score
  have high := e.high
  have peak := e.peak
  let k := j-1-gamma d
  have long : baseSize n ≤ k := query_size hn hd (by omega) (by omega)
  have cost : k+1+gamma d=j := by
    have := gamma_bound hd
    unfold k
    omega
  have space := e.room hd cost (sum_high hi) (by
    intro low
    have := phase low
    have := parity_sum hi
    omega)
  have low := sum_low sh.four
  obtain ⟨q,nq,sub,len,free⟩ := w.free_set (k := k) (by omega)
  rw [show h=h-1+1 by omega]
  refine Tree.ask q (by omega : d-1 ≤ d) (.inr (by omega)) ?_ ?_
  · have smaller : Below d := fun hz lt => prev hz (by omega)
    have rem := avoid_len w.unique nq sub
    obtain ⟨t,neg,cap⟩ := auxiliary (ready hd smaller) (w.negative free)
      (fun p hp => Nat.le_trans (by decide : 3 ≤ 4) (sh.four p hp)) (by omega)
    exact Tree.mono (neg.lift (by omega : t ≤ h-1)) (fun _ hx => noValid hx.1 hx.2)
  · have minsize := base_min hn
    have wp := w.insert nq (by omega) sub free
    have sp := sh.add (p := q) hn hd (by omega)
    have ep : Level n m (d-1) U.length (q::R).length (q::R).flatten.length (h-1) j s := by
      rw [List.flatten_cons,List.length_append,List.length_cons]
      exact e.add hd (by omega)
    have pos := ih (h-1) (by omega) wp sp ep
    rw [show d-1+(q::R).length = d+R.length by rw [List.length_cons]; omega] at pos
    exact Tree.mono pos (fun _ hx => addValid hx.1 hx.2)

theorem construct (hn : 2 ≤ n) (prev : Below n) (h : Nat) : Success n m h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro U R d j s w sh e
    by_cases zero : d = 0
    · subst d
      have le := e.slack
      simp only [total,Nat.zero_mul] at le
      rw [Nat.zero_add]
      exact Tree.lift (sharp_finish (b := 0) w sh.four) (by omega)
    have hd : 1 ≤ d := by omega
    by_cases needCross : 2*d < n ∧ m+1 < odds R
    · obtain ⟨p,q,S,perm,few,lp,lq⟩ := sh.find_cross needCross.1 needCross.2
      obtain ⟨a,p,rfl⟩ : ∃ a t, p = a::t := by
        cases p with
        | nil => simp at lp
        | cons a p => exact ⟨_,_,rfl⟩
      obtain ⟨c,q,rfl⟩ : ∃ c t, q = c::t := by
        cases q with
        | nil => simp at lq
        | cons c q => exact ⟨_,_,rfl⟩
      rw [perm.length_eq]
      exact permute perm (cross_test ih hd (w.perm perm) (sh.perm perm)
        (e.perm perm) few lp lq)
    have phase : 2*d < n → odds R ≤ m+1 := by omega
    by_cases long : ∃ p ∈ R, 2*d+4 ≤ p.length
    · obtain ⟨p,hp,len⟩ := long
      obtain ⟨a,c,p,rfl⟩ : ∃ a c t, p = a::c::t := by
        match p with
        | a::c::p => exact ⟨_,_,_,rfl⟩
        | [] | [_] => simp at len
      have perm := List.perm_cons_erase hp
      have parity : odds R = odds ((a::c::p)::R.erase (a::c::p)) := perm.countP_eq _
      rw [perm.length_eq]
      exact permute perm (internal_test ih hd (w.perm perm) (sh.perm perm)
        (e.perm perm) len (by rwa [←parity]))
    exact large_test hn prev ih hd w sh e
      (fun p hp => Nat.le_of_not_gt (fun big => long ⟨p,hp,big⟩)) phase

/-- The initial gate suffices for the sharp marked upper bound. -/
theorem strategy (w : Family U R) (lo : ∀ p ∈ R, 4 ≤ p.length)
    (hd : 1 ≤ d) (hn : 2 ≤ d+R.length) (prev : Below (d+R.length))
    (gate : R.flatten.length+2*(d+R.length)*(d+1)+R.length*d+3 ≤
      U.length+total gamma d) :
    Solve d (target U.length R.length d R.flatten.length (total gamma d)) U (d+R.length) R := by
  obtain ⟨j,s,e⟩ := start hd rfl gate rfl
  exact construct hn prev _ w (initial lo) e

end HHW.Budget.Equal
