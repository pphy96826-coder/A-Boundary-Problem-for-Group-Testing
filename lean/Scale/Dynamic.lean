import Scale.Checker
import Scale.PackedDiff

namespace HHW.Scale.Dynamic
open Lower Lower.Kernel Boundary.Speed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-!
Evaluate the independent suffix in parallel on all possible universe sizes.
The recurrence uses one guarded subtraction per pool. No profile enumeration
or bound on the number and sizes of independent pools is required.
-/

def Separate (p : List Nat) (P : List (List Nat)) : Prop :=
  ∀ q ∈ P, ∀ a ∈ q, a ∉ p

def Good : List (List Nat) → Prop
  | [] => True
  | p :: P => Separate p P ∧ Good P

def good : List (List Nat) → Bool
  | [] => true
  | p :: P => decide (∀ q ∈ P, ∀ a ∈ q, a ∉ p) && good P

theorem good_sound {P : List (List Nat)} (h : good P = true) : Good P := by
  induction P with
  | nil => exact True.intro
  | cons p P ih =>
    obtain ⟨l, r⟩ := Bool.and_eq_true_iff.mp h
    have sep := of_decide_eq_true l
    exact ⟨sep, ih r⟩

/-- Apply one difference operator for each disjoint, active pool.
    Even an empty active pool is handled by a difference at offset zero. -/
def prep (t u : Nat) : List Nat → Nat
  | [] => t
  | p :: P => step (prep t u P) (u % 63 - diff u p % 63)

private theorem table_lt :
    (List.range 12).all (fun d =>
      (List.range 35).all (fun i => decide (choose (table34 d) i < 2^31))) = true := by
  decide +kernel

theorem prep_lt {d i : Nat} (hd : d ≤ 11) (hi : i ≤ 34) (u : Nat) (P : List Nat) :
    choose (prep (table34 d) u P) i < 2^31 := by
  cases P with
  | nil =>
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp table_lt d (List.mem_range.mpr (Nat.lt_succ_of_le hd)))
      i (List.mem_range.mpr (Nat.lt_succ_of_le hi)))
  | cons p P => exact choose_step_lt hi

private theorem card {X : List Nat} (hx : X.Nodup) (hlen : X.length ≤ 34) :
    pack X % 63 = X.length :=
  Scale.pack_mod hx (by omega)

private theorem surviving {U : List Nat} (p : List Nat) (hu : U.Nodup) (hn : U.length ≤ 34) :
    pack U % 63 - diff (pack U) (pack p) % 63 = (U.filter fun x => x ∈ p).length := by
  have len := (List.filter_append_perm (fun x => decide (x ∈ p)) U).length_eq
  rw [List.length_append] at len
  have eq : (fun x => !decide (x ∈ p)) = (fun x => decide (x ∉ p)) := by
    funext x; by_cases h : x ∈ p <;> simp [h]
  rw [eq] at len
  rw [← pack_avoid, card hu hn, card (X := avoid U p) (List.Pairwise.filter _ hu)
    (Nat.le_trans (List.length_filter_le _ U) hn)]
  unfold avoid
  omega

theorem unchanged {U : List Nat} {p : List Nat} {P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 34) (s : Separate p P) (t : Nat) :
    prep t (pack (avoid U p)) (P.map pack) = prep t (pack U) (P.map pack) := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    have keep : ((avoid U p).filter fun x => x ∈ q) = (U.filter fun x => x ∈ q) := by
      unfold avoid
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h : x ∈ q
      · simp [h, s q List.mem_cons_self x h]
      · simp [h]
    rw [List.map_cons, prep, prep, surviving (U := avoid U p) q (List.Pairwise.filter _ hu)
      (Nat.le_trans (List.length_filter_le _ U) hn), surviving q hu hn, keep,
      ih (fun r hr => s r (List.mem_cons_of_mem _ hr))]

theorem prep_count {U : List Nat} {d : Nat} {P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 34) (hd : d ≤ 11) (g : Good P) :
    choose (prep (table34 d) (pack U) (P.map pack)) (pack U % 63) = count U d P := by
  induction P generalizing U with
  | nil =>
    rw [List.map_nil, prep, card hu hn, choose_eq34 hd hn]
    rfl
  | cons p P ih =>
    obtain ⟨sp, gp⟩ := g
    have h1 : (avoid U p).Nodup := List.Pairwise.filter _ hu
    have h2 : (avoid U p).length ≤ 34 := Nat.le_trans (List.length_filter_le _ U) hn
    have lim : pack U % 63 ≤ 34 := by rwa [card hu hn]
    have hle : diff (pack U) (pack p) % 63 ≤ pack U % 63 := by
      rw [← pack_avoid, card hu hn, card h1 h2]
      exact List.length_filter_le _ U
    have neg := ih h1 h2 gp
    rw [unchanged hu hn sp] at neg
    have total := ih hu hn gp
    have split := count_split U d P p
    rw [List.map_cons, prep, choose_step lim (Nat.sub_le _ _) _ (prep_lt hd lim _ _)]
    · rw [Nat.sub_sub_self hle, ← pack_avoid, neg, total]
      omega
    · rw [Nat.sub_sub_self hle, ← pack_avoid, neg, total]
      omega

def SplitPools (R P : List (List Nat)) : Prop :=
  Good P ∧ ∀ p ∈ R, Separate p P

def quick (d u : Nat) (R P : List Nat) := fastTally (prep (table34 d) u P) u R

theorem quick_eq {U : List Nat} {d : Nat} {R P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 34) (hd : d ≤ 11) (ok : SplitPools R P) :
    quick d (pack U) (R.map pack) (P.map pack) = count U d (R ++ P) := by
  rw [quick, fastTally_eq]
  induction R generalizing U with
  | nil => exact prep_count hu hn hd ok.1
  | cons p R ih =>
    have ok' : SplitPools R P := ⟨ok.1, fun q hq => ok.2 q (List.mem_cons_of_mem _ hq)⟩
    have x := ih (List.Pairwise.filter (fun a => decide (a ∉ p)) hu)
      (Nat.le_trans (List.length_filter_le _ U) hn) ok'
    change tally (prep (table34 d) (pack (avoid U p)) (P.map pack)) (pack (avoid U p)) _ = _ at x
    rw [unchanged hu hn (ok.2 p List.mem_cons_self)] at x
    rw [List.cons_append, List.map_cons, tally, ← pack_avoid, ih hu hn ok', x]
    have split := count_split U d (R ++ P) p
    unfold avoid at split
    omega

theorem quick_avoid {U : List Nat} {d : Nat} {R P : List (List Nat)}
    (hu : U.Nodup) (hn : U.length ≤ 34) (hd : d ≤ 11) (ok : SplitPools R P) (q : List Nat) :
    quick d (diff (pack U) (pack q)) (R.map pack) (P.map pack) = count (avoid U q) d (R ++ P) := by
  rw [← pack_avoid]
  exact quick_eq (List.Pairwise.filter _ hu) (Nat.le_trans (List.length_filter_le _ U) hn) hd ok

def look (left right : Nat) (ws : List Witness) (u d : Nat)
    (r p : List Nat) (total half lo hi : Nat) : Bool :=
  match fetch left lo with
  | 0 =>
    match fetch right hi with
    | 0 => false
    | 1 => decide (half < quick d (diff u hi) r p)
    | i+2 => byIndex ws i lo hi
  | 1 => decide (quick d (diff u lo) r p + half < total)
  | i+2 => byIndex ws i lo hi

private def acceptance (ws : List Witness) (u d : Nat) (r p : List Nat)
    (total half lo hi : Nat) : Bool :=
  ws.any (fun w => blocks w lo hi) ||
  decide (quick d (diff u lo) r p + half < total) ||
  decide (half < quick d (diff u hi) r p)

theorem look_sound {left right : Nat} {ws : List Witness} {u d : Nat}
    {r p : List Nat} {total half lo hi : Nat}
    (ok : look left right ws u d r p total half lo hi = true) :
    acceptance ws u d r p total half lo hi = true := by
  unfold look at ok
  simp only [acceptance, Bool.or_eq_true]
  split at ok
  · split at ok
    · contradiction
    · exact .inr ok
    · exact .inl (.inl (byIndex_sound ok))
  · exact .inl (.inr ok)
  · exact .inl (.inl (byIndex_sound ok))

def dynamicBranches (left right : Nat) (past : List Claim) (ws : List Witness)
    (h : Nat) (U : List Nat) (d : Nat) (R P : List (List Nat)) (total : Nat) : Bool :=
  ws.all (fun w => Scale.checkWitness w past h U d (R ++ P)) &&
    Lower.Kernel.cover U (R ++ P) (look left right ws (pack U) d (R.map pack) (P.map pack) total (2 ^ h))

theorem dynamicBranches_sound {left right : Nat} {past : List Claim} {ws : List Witness}
    {h d : Nat} {U : List Nat} {R P : List (List Nat)}
    (hp : Proven past) (hu : U.Nodup) (hn : U.length ≤ 34) (hd : d ≤ 11)
    (hs : SplitPools R P)
    (ok : dynamicBranches left right past ws h U d R P (count U d (R ++ P)) = true) :
    ¬ Solve (h+1) U d (R ++ P) := by
  intro t
  obtain ⟨q, sub, split⟩ := first_split t
  obtain ⟨r, hr, canon, tr⟩ := canonical_split hu sub split
  obtain ⟨checked, covered⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨lo, hi, hl, hh, b⟩ := Lower.Kernel.cover_sound covered hr canon
  have blocked := look_sound b
  simp only [acceptance, Bool.or_eq_true, decide_eq_true_eq, quick_avoid hu hn hd hs] at blocked
  rcases blocked with (known | yes) | no
  · obtain ⟨w, hw, hit⟩ := List.any_eq_true.mp known
    exact witness_sound hp (List.all_eq_true.mp checked w hw)
      (blocks_sound hit) hl hh tr
  · have bound := count_le hu (tr.pos hl)
    rw [count_split U d (R ++ P) lo] at yes
    exact Nat.not_le_of_lt yes (Nat.add_le_add_left bound _)
  · exact Nat.not_le_of_lt no (count_le (List.Pairwise.filter _ hu) (tr.neg hh))

def test (left right : Nat) (past : List Claim) (ws : List Witness)
    (n d h : Nat) (R P : List (List Nat)) : Bool :=
  let U := List.range n
  let total := quick d (pack U) (R.map pack) (P.map pack)
  decide (n ≤ 34 ∧ d ≤ 11) &&
    (good P && decide (∀ p ∈ R, ∀ q ∈ P, ∀ a ∈ q, a ∉ p)) &&
    (decide (2 ^ h < total) ||
      match h with
      | 0 => false
      | h+1 => dynamicBranches left right past ws h U d R P total)

theorem test_sound {left right : Nat} {past : List Claim} {ws : List Witness}
    {n d h : Nat} {R P : List (List Nat)} (hp : Proven past)
    (ok : test left right past ws n d h R P = true) :
    ¬ Solve h (List.range n) d (R ++ P) := by
  unfold test at ok
  obtain ⟨params, pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨small, packOk⟩ := Bool.and_eq_true_iff.mp params
  obtain ⟨hn, hd⟩ := of_decide_eq_true small
  obtain ⟨g, split⟩ := Bool.and_eq_true_iff.mp packOk
  have disj := of_decide_eq_true split
  have hs : SplitPools R P := ⟨good_sound g, disj⟩
  have len : (List.range n).length ≤ 34 := by simpa
  rw [quick_eq List.nodup_range len hd hs] at pass
  rcases Bool.or_eq_true_iff.mp pass with cap | checks
  · exact Claim.capacity (s := ⟨n,d,h,R ++ P⟩) (of_decide_eq_true cap)
  · cases h with
    | zero => contradiction
    | succ h => exact dynamicBranches_sound hp List.nodup_range len hd hs checks

def dynamicOne (m left right : Nat) (past : List Claim) (e : Entry) : Bool :=
  let s := e.claim
  test left right past e.rules s.n s.d s.h (s.pools.take m) (s.pools.drop m)

theorem dynamicOne_sound {m left right : Nat} {e : Entry} {past : List Claim} (hp : Proven past)
    (ok : dynamicOne m left right past e = true) : e.claim.Hard := by
  unfold dynamicOne at ok
  have s := test_sound hp ok
  rw [List.take_append_drop] at s
  exact s

theorem useDynamic (m h r left right : Nat) {codes : List Nat} (hp : Bundle codes)
    (ok : dynamicOne m left right (pastRows codes) ⟨(Scale.decode h).claim, (Scale.decode r).rules⟩ = true) :
    Stamp h := ⟨dynamicOne_sound (e := ⟨(Scale.decode h).claim, (Scale.decode r).rules⟩) hp.fact ok⟩

end HHW.Scale.Dynamic
