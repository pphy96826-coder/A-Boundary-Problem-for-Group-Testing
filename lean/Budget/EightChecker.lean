import Budget.EightWitness
import Budget.EightUseful
import Boundary.Speed

namespace HHW.Budget.Eight
open Lower (Valid Claim Witness Canon count avoid)
open Lower.Kernel Boundary.Speed
set_option Elab.async false
set_option maxHeartbeats 6000000

/-- An untrusted index into the witness list. The alternate key for
    negative branches distinguishes intervals consisting of large queries. -/
def fetch (hint key : Nat) : Nat :=
  let width := Nat.mod hint 16
  let modulus := Nat.mod (Nat.shiftRight hint 4) 65536
  Nat.mod (Nat.shiftRight hint (Nat.add 20 (Nat.mul width (Nat.mod key modulus))))
    (Nat.shiftLeft 1 width)

def byIndex (ws : List Rule) (i lo hi : Nat) : Bool :=
  match ws[i]? with
  | none => false
  | some w => w.blocks lo hi

private theorem byIndex_sound {ws : List Rule} {i lo hi : Nat}
    (ok : byIndex ws i lo hi = true) :
    ws.any (fun r => r.blocks lo hi) = true := by
  unfold byIndex at ok
  split at ok
  · contradiction
  · rename_i w eq
    exact List.any_eq_true.mpr ⟨w, List.mem_of_getElem? eq, ok⟩

def leftFail (total half n : Nat) := n == 0 || decide (n + half < total)
def rightFail (total half n : Nat) := n == total || decide (half < n)

def inspect (left right : Nat) (ws : List Rule) (b : Nat)
    (no : Nat → Nat) (total half lo hi : Nat) : Bool :=
  if b == 0 && decide (2 < lo % 63) then true else
  match fetch left lo with
  | 0 =>
    match fetch right (2*hi + (if 2 < lo % 63 then 1 else 0)) with
    | 0 => false
    | 1 => rightFail total half (no hi)
    | i+2 => byIndex ws i lo hi
  | 1 => leftFail total half (no lo)
  | i+2 => byIndex ws i lo hi

theorem inspect_sound {left right : Nat} {ws : List Rule} {b : Nat}
    {no : Nat → Nat} {total half lo hi : Nat}
    (ok : inspect left right ws b no total half lo hi = true) :
    (b = 0 ∧ 2 < lo % 63) ∨
    ws.any (fun w => w.blocks lo hi) = true ∨
    leftFail total half (no lo) = true ∨ rightFail total half (no hi) = true := by
  unfold inspect at ok
  split at ok
  · left
    rename_i c
    simpa using c
  right
  split at ok
  · split at ok
    · contradiction
    · exact .inr (.inr ok)
    · exact .inl (byIndex_sound ok)
  · exact .inr (.inl ok)
  · exact .inl (byIndex_sound ok)

def branches (left right : Nat) (past : List Row) (ws : List Rule)
    (b h : Nat) (U : List Nat) (d : Nat) (R : List (List Nat))
    (no : Nat → Nat) (total : Nat) : Bool :=
  decide (1 < total) &&
  ws.all (fun r => r.check past b h U d R) &&
  Lower.Kernel.cover U R (inspect left right ws b no total (2 ^ h))

theorem branches_sound {left right : Nat} {past : List Row} {ws : List Rule}
    {b h d : Nat} {U : List Nat} {R : List (List Nat)} {no : Nat → Nat}
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 27)
    (fn : ∀ q, no (pack q) = count (avoid U q) d R)
    (ok : branches left right past ws b h U d R no (count U d R) = true) :
    ¬ Solve b (h+1) U d R := by
  intro t
  obtain ⟨items, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨multi, checked⟩ := Bool.and_eq_true_iff.mp items
  obtain ⟨c, q, cost, small, sub, canon, tr⟩ := useful hu (of_decide_eq_true multi) t
  obtain ⟨lo, hi, hl, hh, yes⟩ := Lower.Kernel.cover_sound covered sub canon
  have blocked := inspect_sound yes
  simp only [leftFail, rightFail, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, fn] at blocked
  rcases blocked with limit | known | (allHit | manyHit) | (allMiss | manyMiss)
  · have := length_bound hn sub hl
    omega
  · obtain ⟨r, hr, hit⟩ := List.any_eq_true.mp known
    exact r.sound hp (List.all_eq_true.mp checked r hr) hit hn sub hl hh cost small tr.fork
  · have := tr.lo_pos hl
    omega
  · have le := Lower.count_le hu (Tree.forget (tr.fork.pos hl))
    rw [Lower.count_split U d R lo] at manyHit
    exact Nat.not_le_of_lt manyHit (Nat.add_le_add_left le _)
  · exact (Nat.ne_of_lt (tr.hi_lt hh)) allMiss
  · exact Nat.not_le_of_lt manyMiss
      (Lower.count_le (List.Pairwise.filter _ hu) (Tree.forget (tr.fork.neg hh)))

def check (left right : Nat) (past : List Row) (ws : List Rule) (s : Row)
    (no : Nat → Nat) (total : Nat) : Bool :=
  decide (2 ^ s.state.h < total) ||
  match s.state.h with
  | 0 => false
  | h+1 => branches left right past ws s.budget h (List.range s.state.n)
      s.state.d s.state.pools no total

theorem check_sound {left right : Nat} {past : List Row} {ws : List Rule}
    {s : Row} {no : Nat → Nat} {total : Nat}
    (hp : Proven past) (hn : s.state.n ≤ 27)
    (fn : ∀ q, no (pack q) = count (avoid (List.range s.state.n) q) s.state.d s.state.pools)
    (z : total = count (List.range s.state.n) s.state.d s.state.pools)
    (ok : check left right past ws s no total = true) : Hard s.budget s.state := by
  unfold check at ok
  rw [z] at ok
  rcases Bool.or_eq_true_iff.mp ok with cap | val
  · exact fun t => Nat.not_le_of_lt (of_decide_eq_true cap)
      (Lower.count_le List.nodup_range (Tree.forget t))
  · unfold Hard
    cases hh : s.state.h with
    | zero => simp [hh] at val
    | succ h =>
      rw [hh] at val
      exact branches_sound hp List.nodup_range (by simpa) fn val

def basic (left right : Nat) (past : List Row) (ws : List Rule) (s : Row) : Bool :=
  let u := pack (List.range s.state.n)
  let t := table s.state.d
  let p := s.state.pools.map pack
  decide (s.state.n ≤ 27 ∧ s.state.d ≤ 10) &&
  check left right past ws s (fun q => fastTally t (diff u q) p) (fastTally t u p)

theorem basic_sound {left right : Nat} {past : List Row} {ws : List Rule}
    {s : Row} (hp : Proven past) (ok : basic left right past ws s = true) :
    Hard s.budget s.state := by
  unfold basic at ok
  obtain ⟨small, val⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  have len : (List.range s.state.n).length ≤ 27 := by simpa
  apply check_sound hp hn _ _ val
  · intro q
    exact (fastTally_eq ..).trans (tally_avoid _ List.nodup_range len hd q)
  · exact (fastTally_eq ..).trans (tally_eq _ List.nodup_range len hd)

end HHW.Budget.Eight
