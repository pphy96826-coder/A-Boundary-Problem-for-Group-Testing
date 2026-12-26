import Model

/-!
# Concrete adaptive OR testing

The first Boolean is item 0, the least significant bit. Each internal node
of an `ORTree n` stores a nonempty subset of the n items. Its two subtrees
are selected by an OR over the selected coordinates of the unknown vector.
-/

namespace HHW

/-- Encode an item vector as a mask, least significant bit first. -/
def encode : List Bool → Nat
  | [] => 0
  | b :: xs => 2 * encode xs + b.toNat

/-- Read exactly the low n bits, padding with false when needed. -/
def bits : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: bits n (x / 2)

@[simp] theorem bits_length (n x : Nat) : (bits n x).length = n := by
  induction n generalizing x <;> simp [bits, *]

theorem encode_lt (xs : List Bool) : encode xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [List.length_cons, Nat.pow_succ, encode]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem encode_cons_mod_two (b : Bool) (xs : List Bool) :
    encode (b :: xs) % 2 = 1 ↔ b = true := by
  cases b <;> simp [encode] <;> omega

theorem encode_cons_div_two (b : Bool) (xs : List Bool) :
    encode (b :: xs) / 2 = encode xs := by
  cases b <;> simp [encode] <;> omega

@[simp] theorem bits_encode (xs : List Bool) : bits xs.length (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have low : (encode (b :: xs) % 2 == 1) = b := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, encode_cons_mod_two]
    rw [List.length_cons, bits, low, encode_cons_div_two, ih]

theorem encode_bits_of_lt {n x : Nat} (hx : x < 2 ^ n) : encode (bits n x) = x := by
  induction n generalizing x with
  | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).symm
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    rw [bits, encode, ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hx)]
    have rem : (x % 2 == 1).toNat = x % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with he | he <;> rw [he] <;> rfl
    rw [rem, Nat.add_comm, Nat.mod_add_div]

theorem encode_inj {xs ys : List Bool} (len : xs.length = ys.length)
    (eq : encode xs = encode ys) : xs = ys := by
  have h := bits_encode xs
  rw [len, eq, bits_encode] at h
  exact h.symm

theorem encode_eq_zero_iff (xs : List Bool) : encode xs = 0 ↔ true ∉ xs := by
  induction xs with
  | nil => simp [encode]
  | cons b xs ih => cases b <;> simp [encode, Nat.mul_eq_zero, ih]

/-- Every item vector occurs at its length and Hamming weight. -/
theorem encode_mem_masks (xs : List Bool) :
    encode xs ∈ masks xs.length (xs.count true) := by
  induction xs with
  | nil => simp [masks, encode]
  | cons b xs ih =>
    rw [List.length_cons]
    cases b with
    | true =>
      rw [List.count_cons_self, masks]
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨encode xs, ih, rfl⟩))
    | false =>
      rw [List.count_cons_of_ne (by decide : false ≠ true)]
      cases hc : xs.count true with
      | zero =>
        have he := (encode_eq_zero_iff xs).mpr (List.count_eq_zero.mp hc)
        simp [masks, encode, he]
      | succ d =>
        rw [hc] at ih
        rw [masks]
        exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨encode xs, ih, rfl⟩))

/-- The mask enumeration contains exactly the encodings of the promised inputs. -/
theorem mem_masks_iff {n d x : Nat} :
    x ∈ masks n d ↔ ∃ xs : List Bool, xs.length = n ∧ xs.count true = d ∧ encode xs = x := by
  constructor
  · intro hx
    induction n generalizing d x with
    | zero =>
      cases d <;> simp [masks] at hx
      exact ⟨[], rfl, rfl, hx.symm⟩
    | succ n ih =>
      cases d with
      | zero =>
        simp [masks] at hx
        refine ⟨List.replicate (n + 1) false, List.length_replicate, ?_, ?_⟩
        · simp [List.count_replicate]
        · simp [hx, encode_eq_zero_iff]
      | succ d =>
        rw [masks, List.mem_append, List.mem_map, List.mem_map] at hx
        rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · obtain ⟨ys, hn, hd, rfl⟩ := ih hy
          exact ⟨false :: ys, by simp [hn], by simp [hd], rfl⟩
        · obtain ⟨ys, hn, hd, rfl⟩ := ih hy
          exact ⟨true :: ys, by simp [hn], by simp [hd], rfl⟩
  · rintro ⟨xs, rfl, rfl, rfl⟩
    exact encode_mem_masks xs

theorem mem_masks_iff_bits {n d x : Nat} :
    x ∈ masks n d ↔ x < 2 ^ n ∧ (bits n x).count true = d := by
  rw [mem_masks_iff]
  constructor
  · rintro ⟨xs, rfl, rfl, rfl⟩
    exact ⟨encode_lt xs, by rw [bits_encode]⟩
  · rintro ⟨hx, hd⟩
    exact ⟨bits n x, bits_length .., hd, encode_bits_of_lt hx⟩

/-- OR of the defect flags at all positions selected by the pool. -/
def poolOr : List Bool → List Bool → Bool
  | p :: ps, b :: xs => (p && b) || poolOr ps xs
  | _, _ => false

/-- A positive test means some item is both selected and defective. -/
theorem poolOr_eq_true_iff (ps xs : List Bool) :
    poolOr ps xs = true ↔ ∃ i : Nat, ps[i]? = some true ∧ xs[i]? = some true := by
  induction ps generalizing xs with
  | nil => simp [poolOr]
  | cons p ps ih =>
    cases xs with
    | nil => simp [poolOr]
    | cons b xs =>
      rw [poolOr, Bool.or_eq_true, Bool.and_eq_true, ih]
      constructor
      · rintro (⟨hp, hb⟩ | ⟨i, hp, hb⟩)
        · exact ⟨0, congrArg some hp, congrArg some hb⟩
        · exact ⟨i + 1, hp, hb⟩
      · rintro ⟨_ | i, hp, hb⟩
        · exact .inl ⟨Option.some.inj hp, Option.some.inj hb⟩
        · exact .inr ⟨i, hp, hb⟩

private theorem hit_cons (q : Nat) (b : Bool) (xs : List Bool) :
    hit q (encode (b :: xs)) = (((q % 2 == 1) && b) || hit (q / 2) (encode xs)) := by
  have split (k : Nat) : k ≠ 0 ↔ k % 2 = 1 ∨ k / 2 ≠ 0 := by
    constructor
    · intro ne
      rcases Nat.mod_two_eq_zero_or_one k with he | he
      · right
        intro hd
        have eq := Nat.mod_add_div k 2
        rw [he, hd] at eq
        exact ne eq.symm
      · exact .inl he
    · rintro (he | he) rfl <;> simp at he
  apply Bool.eq_iff_iff.mpr
  simp only [hit, bne_iff_ne, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rw [split (q &&& encode (b :: xs)), Nat.and_mod_two_eq_one, Nat.and_div_two,
      encode_cons_mod_two, encode_cons_div_two]

/-- Bits above the input length have no effect, even for an arbitrary Nat query. -/
theorem poolOr_bits (q : Nat) (xs : List Bool) :
    poolOr (bits xs.length q) xs = hit q (encode xs) := by
  induction xs generalizing q with
  | nil => simp [poolOr, bits, hit, encode]
  | cons b xs ih => rw [List.length_cons, bits, poolOr, ih, hit_cons]

theorem poolOr_encode {ps xs : List Bool} (len : ps.length = xs.length) :
    poolOr ps xs = hit (encode ps) (encode xs) := by
  rw [← poolOr_bits, ← len, bits_encode]

/-- A legal pool is a nonempty choice of positions among the n items. -/
structure Pool (n : Nat) where
  items : List Bool
  length_eq : items.length = n
  nonempty : true ∈ items

/-- A finite adaptive testing strategy, with a full n-bit answer at every leaf. -/
inductive ORTree (n : Nat) where
  | leaf (answer : List Bool) (length_eq : answer.length = n)
  | ask (pool : Pool n) (no yes : ORTree n)

namespace ORTree

variable {n : Nat}

/-- Worst-case number of tests. -/
def height : ORTree n → Nat
  | .leaf .. => 0
  | .ask _ no yes => max no.height yes.height + 1

/-- Follow each observed OR answer and return the vector written at the leaf. -/
def eval : ORTree n → List Bool → List Bool
  | .leaf answer _, _ => answer
  | .ask pool no yes, xs =>
    if poolOr pool.items xs then yes.eval xs else no.eval xs

/-- Every test has both outcomes possible on inputs consistent with its path. -/
def Pruned : ORTree n → (List Bool → Prop) → Prop
  | .leaf .., _ => True
  | .ask pool no yes, Q =>
    let branch (b : Bool) (xs : List Bool) := Q xs ∧ poolOr pool.items xs = b
    (∃ xs, branch false xs) ∧ (∃ xs, branch true xs) ∧
      no.Pruned (branch false) ∧ yes.Pruned (branch true)

end ORTree

/-- Compile a mask proof for any finite family of promised vectors.
    An absent outcome lets us keep just the other subtree. If both outcomes
    occur, the positive witness certifies that the truncated pool is nonempty. -/
theorem Can.exists_pruned {n h : Nat} {P : Nat → Prop} (c : Can h P)
    (Q : List Bool → Prop) (candidates : List (List Bool))
    (mem : ∀ xs, xs ∈ candidates ↔ Q xs)
    (len : ∀ xs, Q xs → xs.length = n)
    (inc : ∀ xs, Q xs → P (encode xs)) :
    ∃ t : ORTree n, t.height ≤ h ∧ t.Pruned Q ∧ ∀ xs, Q xs → t.eval xs = xs := by
  induction c generalizing Q candidates with
  | leaf one =>
    cases candidates with
    | nil =>
      refine ⟨.leaf (List.replicate n false) List.length_replicate, Nat.zero_le _, trivial, ?_⟩
      intro xs hx
      exact False.elim (List.not_mem_nil ((mem xs).mpr hx))
    | cons xs rest =>
      have hx := (mem xs).mp List.mem_cons_self
      refine ⟨.leaf xs (len xs hx), Nat.zero_le _, trivial, ?_⟩
      intro ys hy
      exact encode_inj ((len xs hx).trans (len ys hy).symm)
        (one _ _ (inc xs hx) (inc ys hy))
  | @ask h P q _ _ ihNo ihYes =>
    let ps := bits n q
    let branch (b : Bool) (xs : List Bool) := Q xs ∧ poolOr ps xs = b
    let sub (b : Bool) := candidates.filter fun xs => poolOr ps xs == b
    have sub_mem (b : Bool) (xs : List Bool) : xs ∈ sub b ↔ branch b xs := by
      simp [sub, branch, mem]
    have answer (xs : List Bool) (hx : Q xs) : poolOr ps xs = hit q (encode xs) := by
      unfold ps
      rw [← len xs hx, poolOr_bits]
    have outcome (b : Bool) :
        (∃ xs, branch b xs) ∨ ∀ xs, Q xs → hit q (encode xs) = !b := by
      cases hs : sub b with
      | nil =>
        right
        intro xs hx
        rw [← answer xs hx]
        apply Bool.eq_not_of_ne
        intro he
        have hmem := (sub_mem b xs).mpr ⟨hx, he⟩
        rw [hs] at hmem
        exact List.not_mem_nil hmem
      | cons xs rest =>
        exact .inl ⟨xs, (sub_mem b xs).mp (by rw [hs]; exact List.mem_cons_self)⟩
    rcases outcome false with neg | alwaysYes
    case inr =>
      obtain ⟨t, ht, ok⟩ := ihYes Q candidates mem len
        (fun xs hx => ⟨inc xs hx, alwaysYes xs hx⟩)
      exact ⟨t, Nat.le_succ_of_le ht, ok⟩
    rcases outcome true with pos | alwaysNo
    case inr =>
      obtain ⟨t, ht, ok⟩ := ihNo Q candidates mem len
        (fun xs hx => ⟨inc xs hx, alwaysNo xs hx⟩)
      exact ⟨t, Nat.le_succ_of_le ht, ok⟩
    have pool_nonempty : true ∈ ps := by
      obtain ⟨xs, _, hpos⟩ := pos
      obtain ⟨_, hp, _⟩ := (poolOr_eq_true_iff ps xs).mp hpos
      exact List.mem_of_getElem? hp
    have sub_len (b : Bool) (xs : List Bool) (hx : branch b xs) :=
      len xs hx.1
    have sub_inc (b : Bool) (xs : List Bool) (hx : branch b xs) :
        P (encode xs) ∧ hit q (encode xs) = b :=
      ⟨inc xs hx.1, (answer xs hx.1).symm.trans hx.2⟩
    obtain ⟨no, hn, pn, en⟩ :=
      ihNo (branch false) (sub false) (sub_mem false) (sub_len false) (sub_inc false)
    obtain ⟨yes, hy, py, ey⟩ :=
      ihYes (branch true) (sub true) (sub_mem true) (sub_len true) (sub_inc true)
    refine ⟨.ask ⟨ps, bits_length .., pool_nonempty⟩ no yes,
      Nat.succ_le_succ (Nat.max_le.mpr ⟨hn, hy⟩), ⟨neg, pos, pn, py⟩, ?_⟩
    intro xs hx
    cases he : poolOr ps xs with
    | false => simpa [ORTree.eval, he] using en xs ⟨hx, he⟩
    | true => simpa [ORTree.eval, he] using ey xs ⟨hx, he⟩

/-- The concrete tree asks only legal nonempty pools, never spends a test
    on a forced outcome, and recovers every n-bit input with exactly d defects. -/
theorem Solvable.exists_pruned_tree {n d h : Nat} (s : Solvable n d h) :
    ∃ t : ORTree n, t.height ≤ h ∧
      t.Pruned (fun xs => xs.length = n ∧ xs.count true = d) ∧
      ∀ xs : List Bool, xs.length = n → xs.count true = d → t.eval xs = xs := by
  let Q (xs : List Bool) := xs.length = n ∧ xs.count true = d
  have mem (xs : List Bool) : xs ∈ (masks n d).map (bits n) ↔ Q xs := by
    rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨bits_length .., (mem_masks_iff_bits.mp hx).2⟩
    · rintro ⟨hn, hd⟩
      exact ⟨encode xs, mem_masks_iff.mpr ⟨xs, hn, hd, rfl⟩, by rw [← hn, bits_encode]⟩
  obtain ⟨t, ht, hp, he⟩ := Can.exists_pruned s Q _ mem (fun _ hx => hx.1)
    (fun xs hx => mem_masks_iff.mpr ⟨xs, hx.1, hx.2, rfl⟩)
  exact ⟨t, ht, hp, fun xs hn hd => he xs ⟨hn, hd⟩⟩

theorem Solvable.exists_tree {n d h : Nat} (s : Solvable n d h) :
    ∃ t : ORTree n, t.height ≤ h ∧
      ∀ xs : List Bool, xs.length = n → xs.count true = d → t.eval xs = xs := by
  obtain ⟨t, ht, _, he⟩ := s.exists_pruned_tree
  exact ⟨t, ht, he⟩

/-- Conversely, a concrete tree gives a mask proof with the same test budget. -/
theorem ORTree.toCan {n h : Nat} {P : Nat → Prop} (t : ORTree n) (ht : t.height ≤ h)
    (bound : ∀ x, P x → x < 2 ^ n)
    (correct : ∀ x, P x → t.eval (bits n x) = bits n x) : Can h P := by
  induction t generalizing h P with
  | leaf answer _ =>
    apply Can.leaf
    intro x y hx hy
    have eq : bits n x = bits n y := (correct x hx).symm.trans (correct y hy)
    have he := congrArg encode eq
    rwa [encode_bits_of_lt (bound x hx), encode_bits_of_lt (bound y hy)] at he
  | ask p no yes ihNo ihYes =>
    cases h with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ht)
    | succ h =>
      have heights := Nat.max_le.mp (Nat.le_of_succ_le_succ ht)
      have answer (x : Nat) (hx : P x) :
          poolOr p.items (bits n x) = hit (encode p.items) x := by
        rw [poolOr_encode (p.length_eq.trans (bits_length n x).symm),
            encode_bits_of_lt (bound x hx)]
      apply Can.ask (encode p.items)
      · apply ihNo heights.1 (fun x hx => bound x hx.1)
        rintro x ⟨hx, he⟩
        simpa [eval, answer x hx, he] using correct x hx
      · apply ihYes heights.2 (fun x hx => bound x hx.1)
        rintro x ⟨hx, he⟩
        simpa [eval, answer x hx, he] using correct x hx

/-- The mask model and exact identification by adaptive OR tests are equivalent. -/
theorem solvable_iff_exists_tree {n d h : Nat} :
    Solvable n d h ↔ ∃ t : ORTree n, t.height ≤ h ∧
      ∀ xs : List Bool, xs.length = n → xs.count true = d → t.eval xs = xs := by
  constructor
  · exact Solvable.exists_tree
  · rintro ⟨t, ht, he⟩
    exact t.toCan ht (fun _ hx => (mem_masks_iff_bits.mp hx).1)
      (fun x hx => he (bits n x) (bits_length ..) (mem_masks_iff_bits.mp hx).2)

end HHW
