import Budget.EightIndependent
import Budget.EightData

namespace HHW.Budget.Eight.Table
open Lower Lower.Kernel
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

/- Specialization at the small arities in the certificate shortens
   reductions in the kernel. The two general recurrences are unchanged. -/
private def piece (u p : Nat) := slot (Nat.mod (Nat.land u p) 63)

def score (u : Nat) : List Nat → Nat
  | [] => 0
  | [p0] => (Nat.add 0 (piece u p0))
  | [p0, p1] => (Nat.add (Nat.add 0 (piece u p1)) (piece u p0))
  | [p0, p1, p2] => (Nat.add (Nat.add (Nat.add 0 (piece u p2)) (piece u p1)) (piece u p0))
  | [p0, p1, p2, p3] => (Nat.add (Nat.add (Nat.add (Nat.add 0 (piece u p3)) (piece u p2)) (piece u p1)) (piece u p0))
  | [p0, p1, p2, p3, p4] => (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (piece u p4)) (piece u p3)) (piece u p2)) (piece u p1)) (piece u p0))
  | [p0, p1, p2, p3, p4, p5] => (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (piece u p5)) (piece u p4)) (piece u p3)) (piece u p2)) (piece u p1)) (piece u p0))
  | [p0, p1, p2, p3, p4, p5, p6] => (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (piece u p6)) (piece u p5)) (piece u p4)) (piece u p3)) (piece u p2)) (piece u p1)) (piece u p0))
  | [p0, p1, p2, p3, p4, p5, p6, p7] => (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 0 (piece u p7)) (piece u p6)) (piece u p5)) (piece u p4)) (piece u p3)) (piece u p2)) (piece u p1)) (piece u p0))
  | P => profile u P

theorem score_eq (u : Nat) (P : List Nat) : score u P = profile u P := by
  unfold score
  split <;> rfl

private def td (u p : Nat) := Nat.xor u (Nat.land u p)
private def m0 (f : Nat → Nat) (u : Nat) := f u
private def m1 (f : Nat → Nat) (u p0 : Nat) := Nat.sub (m0 f u ) (m0 f (td u p0) )
private def m2 (f : Nat → Nat) (u p0 p1 : Nat) := Nat.sub (m1 f u p1) (m1 f (td u p0) p1)
private def m3 (f : Nat → Nat) (u p0 p1 p2 : Nat) := Nat.sub (m2 f u p1 p2) (m2 f (td u p0) p1 p2)
private def m4 (f : Nat → Nat) (u p0 p1 p2 p3 : Nat) := Nat.sub (m3 f u p1 p2 p3) (m3 f (td u p0) p1 p2 p3)
private def m5 (f : Nat → Nat) (u p0 p1 p2 p3 p4 : Nat) := Nat.sub (m4 f u p1 p2 p3 p4) (m4 f (td u p0) p1 p2 p3 p4)
private def m6 (f : Nat → Nat) (u p0 p1 p2 p3 p4 p5 : Nat) := Nat.sub (m5 f u p1 p2 p3 p4 p5) (m5 f (td u p0) p1 p2 p3 p4 p5)
private def m7 (f : Nat → Nat) (u p0 p1 p2 p3 p4 p5 p6 : Nat) := Nat.sub (m6 f u p1 p2 p3 p4 p5 p6) (m6 f (td u p0) p1 p2 p3 p4 p5 p6)
private def m8 (f : Nat → Nat) (u p0 p1 p2 p3 p4 p5 p6 p7 : Nat) := Nat.sub (m7 f u p1 p2 p3 p4 p5 p6 p7) (m7 f (td u p0) p1 p2 p3 p4 p5 p6 p7)

def shortMix (f : Nat → Nat) (u : Nat) : List Nat → Nat
  | [] => m0 f u
  | [p0] => m1 f u p0
  | [p0, p1] => m2 f u p0 p1
  | [p0, p1, p2] => m3 f u p0 p1 p2
  | [p0, p1, p2, p3] => m4 f u p0 p1 p2 p3
  | [p0, p1, p2, p3, p4] => m5 f u p0 p1 p2 p3 p4
  | [p0, p1, p2, p3, p4, p5] => m6 f u p0 p1 p2 p3 p4 p5
  | [p0, p1, p2, p3, p4, p5, p6] => m7 f u p0 p1 p2 p3 p4 p5 p6
  | [p0, p1, p2, p3, p4, p5, p6, p7] => m8 f u p0 p1 p2 p3 p4 p5 p6 p7
  | R => mix f u R

theorem shortMix_eq (f : Nat → Nat) (u : Nat) (R : List Nat) : shortMix f u R = mix f u R := by
  unfold shortMix
  split <;> rfl

def quick (d : Nat) (R P : List Nat) (u : Nat) : Nat :=
  let t := block d P.length
  shortMix (fun v => sample t (score v P) (Nat.mod v 63)) u R

theorem quick_eq {U : List Nat} {d : Nat} (R P : List (List Nat))
    (hu : U.Nodup) (hn : U.length ≤ 27) (hd : 1 ≤ d ∧ d ≤ 8)
    (len : P.length ≤ 8) (g : Good P) :
    quick d (R.map pack) (P.map pack) (pack U) = count U d (R ++ P) := by
  simp only [quick, shortMix_eq, score_eq]
  exact mixed R P hu hn hd len g

def test (left right : Nat) (past : List Row) (ws : List Rule)
    (n d h b : Nat) (R P : List (List Nat)) : Bool :=
  let u := pack (List.range n)
  let f := quick d (R.map pack) (P.map pack)
  decide (n ≤ 27 ∧ (1 ≤ d ∧ d ≤ 8) ∧ P.length ≤ 8) && good P &&
    check left right past ws ⟨b,n,d,h,R++P⟩ (fun q => f (diff u q)) (f u)

theorem test_sound {left right : Nat} {past : List Row} {ws : List Rule}
    {n d h b : Nat} {R P : List (List Nat)} (hp : Proven past)
    (ok : test left right past ws n d h b R P = true) :
    Hard b ⟨n,d,h,R++P⟩ := by
  unfold test at ok
  obtain ⟨params, yes⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨le, gd⟩ := Bool.and_eq_true_iff.mp params
  obtain ⟨hn, hd, len⟩ := of_decide_eq_true le
  have hu := List.nodup_range (n := n)
  have size : (List.range n).length ≤ 27 := by simpa
  apply check_sound hp hn _ _ yes
  · intro q
    change quick d (R.map pack) (P.map pack) (diff (pack (List.range n)) (pack q)) = _
    rw [← pack_avoid]
    exact quick_eq _ _ (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ _) size)
      hd len (good_sound gd)
  · exact quick_eq _ _ hu size hd len (good_sound gd)

def fast (m left right : Nat) (past : List Row) (ws : List Rule) (s : Row) : Bool :=
  let v := s.state
  test left right past ws v.n v.d v.h s.budget (v.pools.take m) (v.pools.drop m)

theorem fast_sound {m left right : Nat} {past : List Row} {ws : List Rule} {s : Row}
    (hp : Proven past) (ok : fast m left right past ws s = true) : s.proved := by
  unfold fast at ok
  have good := test_sound hp ok
  rw [List.take_append_drop] at good
  exact good

theorem useFast {head : Nat} (m record l r : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : fast m l r (codes.map decode) (rules record) (decode head) = true) :
    Stamp head := ⟨fast_sound hp.fact ok⟩

end HHW.Budget.Eight.Table
