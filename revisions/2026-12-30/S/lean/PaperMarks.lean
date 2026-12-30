import HSum

/-! Multiplicity vectors for the marks in Section 3. Indices run through range k,
including the last column. The values outside this range are never used. -/

namespace P66.PaperMarks
open Finset Horizontal Rep

variable {R : Rep} {a d i x t k : ℕ}

/-- An occurrence at one specified index, before grouping into columns. -/
def hit (s : Finset ℕ) (x : ℕ) : ℕ := if x ∈ s then 1 else 0

@[simp] theorem hit_pos {s : Finset ℕ} : 0 < hit s x ↔ x ∈ s := by
  by_cases h : x ∈ s <;> simp [hit, h]

theorem hit_sum {s : Finset ℕ} (hs : s ⊆ range k) :
    ∑ x ∈ range k, hit s x = s.card := by
  simp only [hit, sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.mpr hs]

/-- Put the extra contribution on the last column, including at width one. -/
def last (k x v : ℕ) : ℕ := if x + 1 = k then v else 0

theorem last_sum (hk : 1 ≤ k) (v : ℕ) : ∑ x ∈ range k, last k x v = v := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [last]

/-- The two different edges rooted at physical start x, in the order L-U, U-next L. -/
def rooted (R : Rep) (a t x : ℕ) : ℕ :=
  hit (R.pairZeros a t) (2 * x) + hit (R.pairZeros a t) (2 * x + 1)

/-- A, B and (only for odd width) the extra start T. -/
def pair (R : Rep) (a t x : ℕ) : ℕ :=
  rooted R a t x + rooted R a t (R.shape.k + x) +
    last R.shape.k x (if a % 2 = 1 then rooted R a t (2 * R.shape.k) else 0)

/-- Missing lower bits less the selected diameter. -/
def folded (R : Rep) (x : ℕ) : ℕ :=
  hit R.missingLow x + hit R.missingLow (R.shape.k + x) - hit R.diameters x

/-- Odd top, in order Aᵢ→Bᵢ, Bᵢ₊₁→Aᵢ (T→A_last at the end), B₀→T. -/
def odd (R : Rep) (x : ℕ) : ℕ :=
  hit R.topZeros x + hit R.topZeros (R.shape.k + 1 + x) +
    last R.shape.k x (hit R.topZeros R.shape.k)

/-- Tail vector in the four residues. -/
def tail (R : Rep) (a x : ℕ) : ℕ :=
  if a = 0 then folded R x
  else if a = 2 then hit (range R.shape.k \ R.rowSet 2 (2 * R.shape.m)) x
  else if a = 3 then odd R x else 0

/-- All ordinary pairs are added with multiplicity, followed by the remainder. -/
def countAt (R : Rep) (a x : ℕ) : ℕ :=
  (∑ t ∈ range R.shape.m, pair R a t x) + tail R a x

/-- Total mass of the vector. -/
def total (R : Rep) (a : ℕ) : ℕ := ∑ x ∈ range R.shape.k, countAt R a x

theorem sum_interleave (f : ℕ → ℕ) (n : ℕ) :
    ∑ x ∈ range n, (f (2*x) + f (2*x+1)) = ∑ y ∈ range (2*n), f y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_succ, sum_range_succ, add_assoc]

theorem pair_sum (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (ht : t < R.shape.m) :
    ∑ x ∈ range R.shape.k, pair R a t x = 2 * R.pairLoss a t := by
  have hs : R.pairZeros a t ⊆ range (2 * R.shape.width a) := filter_subset _ _
  have hb : (R.pairBits a t).card ≤ R.shape.width a := pair_capacity hk hc he ht
  have hz : ∑ x ∈ range (R.shape.width a), rooted R a t x = 2 * R.pairLoss a t := by
    unfold rooted
    rw [sum_interleave, hit_sum hs, (pair_defect hk hc he ht _).mp (Nat.add_sub_of_le hb)]
    rfl
  unfold pair
  rw [sum_add_distrib, last_sum hk, sum_add_distrib, ← sum_range_add, ← two_mul, ← hz]
  unfold Layout.width
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with h | h
  · simp [h]
  · rw [if_pos h, h, sum_range_succ]

theorem folded_selected (hc : R.bits 0 ⊆ R.shape.cells 0) (he : R.edges 0)
    (hd : x ∈ R.diameters) : folded R x = 1 := by
  obtain ⟨h₁, h₂⟩ := forced_missing hc he hd
  simp [folded, hit, h₁, h₂, hd]

theorem folded_balance (hc : R.bits 0 ⊆ R.shape.cells 0) (he : R.edges 0) (x : ℕ) :
    folded R x + hit R.diameters x =
      hit R.missingLow x + hit R.missingLow (R.shape.k + x) := by
  by_cases hd : x ∈ R.diameters
  · obtain ⟨h₁, h₂⟩ := forced_missing hc he hd
    simp [hit, folded_selected hc he hd, h₁, h₂, hd]
  · simp [folded, hit, hd]

/-- No truncated subtraction. Each of the three terms represents the physical bit. -/
theorem folded_bits (hc : R.bits 0 ⊆ R.shape.cells 0) (he : R.edges 0)
    (hx : x < R.shape.k) :
    folded R x + hit (R.rowSet 0 (2 * R.shape.m)) x +
      hit (R.rowSet 0 (2 * R.shape.m)) (R.shape.k + x) + hit R.diameters x = 2 := by
  have h := folded_balance hc he x
  have aux (y : ℕ) (hy : y < R.shape.width 0) :
      hit R.missingLow y + hit (R.rowSet 0 (2 * R.shape.m)) y = 1 := by
    by_cases hm : y ∈ R.rowSet 0 (2 * R.shape.m) <;>
      simp only [hit, missingLow, mem_sdiff, mem_range, hy, hm] <;> simp
  have h₁ := aux x (by unfold Layout.width; omega)
  have h₂ := aux (R.shape.k + x) (by unfold Layout.width; omega)
  omega

theorem folded_sum (hc : R.bits 0 ⊆ R.shape.cells 0) (he : R.edges 0) :
    ∑ x ∈ range R.shape.k, folded R x = R.tailLoss 0 := by
  have hm : R.missingLow ⊆ range (R.shape.k + R.shape.k) := by
    rw [← two_mul]
    exact sdiff_subset
  have h := sum_congr (s₁ := range R.shape.k) rfl (fun x _ ↦ folded_balance hc he x)
  rw [sum_add_distrib, sum_add_distrib, hit_sum (diameter_bound hc), ← sum_range_add,
    hit_sum hm] at h
  have hz := (zero_defect hc he).2 (R.tailLoss 0)
    (Nat.add_sub_of_le (zero_defect hc he).1)
  omega

theorem odd_sum (hk : 1 ≤ R.shape.k) (hc : R.bits 3 ⊆ R.shape.cells 3) (he : R.edges 3) :
    ∑ x ∈ range R.shape.k, odd R x = 2 * R.tailLoss 3 + 1 := by
  have hs : R.topZeros ⊆ range (R.shape.k + 1 + R.shape.k) := by
    rw [show R.shape.k + 1 + R.shape.k = R.shape.width 3 by rw [top_width]; omega]
    exact sdiff_subset
  have h := hit_sum hs
  rw [sum_range_add, sum_range_succ] at h
  have hz := (top_defect hc he (R.tailLoss 3)).mp
    (Nat.add_sub_of_le (tail_capacity (by decide : 3 < 4) hc he))
  unfold odd
  rw [sum_add_distrib, last_sum hk, sum_add_distrib]
  omega

theorem tail_sum (ha : a < 4) (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) :
    ∑ x ∈ range R.shape.k, tail R a x =
      if a = 3 then 2 * R.tailLoss a + 1 else R.tailLoss a := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
  · exact folded_sum hc he
  · simp [tail, tailLoss, tailCap]
  · have hs : range R.shape.k \ R.rowSet 2 (2 * R.shape.m) ⊆ range R.shape.k :=
      sdiff_subset
    change ∑ x ∈ range R.shape.k, hit (range R.shape.k \ R.rowSet 2 (2 * R.shape.m)) x =
      R.shape.k - (R.tailBits 2).card
    rw [hit_sum hs]
    have h := tail_two_defect hc
    omega
  · exact odd_sum hk hc he

theorem total_eq (ha : a < 4) (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) :
    total R a = 2 * (∑ t ∈ range R.shape.m, R.pairLoss a t) +
      (if a = 3 then 2 * R.tailLoss a + 1 else R.tailLoss a) := by
  unfold total countAt
  rw [sum_add_distrib, sum_comm, tail_sum ha hk hc he, mul_sum]
  exact congrArg (· + _) (sum_congr rfl fun _ ht ↦ pair_sum hk hc he (mem_range.mp ht))

/-- Physical starts of the three classes of odd-top edges. -/
theorem top_A (hx : x < R.shape.k) :
    x ∈ R.topZeros ↔ (2 * R.shape.m, x) ∉ R.bits 3 ∧
      (2 * R.shape.m, R.shape.k + x) ∉ R.bits 3 := by
  have hw := top_width R
  rw [mem_topZeros, Nat.mod_eq_of_lt (by omega), Nat.add_comm x R.shape.k,
    and_iff_right (by omega)]

theorem top_B_next (hx : x < R.shape.k) :
    R.shape.k + 1 + x ∈ R.topZeros ↔ (2 * R.shape.m, x) ∉ R.bits 3 ∧
      (2 * R.shape.m, R.shape.k + x + 1) ∉ R.bits 3 := by
  have hw := top_width R
  rw [mem_topZeros, show R.shape.k + 1 + x + R.shape.k = x + R.shape.width 3 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), and_iff_right (by omega), and_comm,
    show R.shape.k + 1 + x = R.shape.k + x + 1 by omega]

theorem top_B_zero (R : Rep) :
    R.shape.k ∈ R.topZeros ↔ (2 * R.shape.m, R.shape.k) ∉ R.bits 3 ∧
      (2 * R.shape.m, 2 * R.shape.k) ∉ R.bits 3 := by
  have hw := top_width R
  rw [mem_topZeros, Nat.mod_eq_of_lt (by omega), ← two_mul, and_iff_right (by omega)]

theorem odd_last (hk : 1 ≤ R.shape.k) :
    odd R (R.shape.k - 1) = hit R.topZeros (R.shape.k - 1) +
      hit R.topZeros (2 * R.shape.k) + hit R.topZeros R.shape.k := by
  unfold odd last
  rw [if_pos (by omega), show R.shape.k + 1 + (R.shape.k - 1) = 2 * R.shape.k by omega]

theorem pair_last (hk : 1 ≤ R.shape.k) (a t : ℕ) :
    pair R a t (R.shape.k - 1) = rooted R a t (R.shape.k - 1) +
      rooted R a t (2 * R.shape.k - 1) +
      (if a % 2 = 1 then rooted R a t (2 * R.shape.k) else 0) := by
  unfold pair last
  rw [if_pos (by omega), show R.shape.k + (R.shape.k - 1) = 2 * R.shape.k - 1 by omega]

/-- Empty-edge indicator in cell coordinates. -/
def vacant (B : Finset (ℕ × ℕ)) (u v : ℕ × ℕ) : ℕ :=
  if u ∉ B ∧ v ∉ B then 1 else 0

/-- All starts, including T and the wrap to start zero. -/
theorem rooted_bits (hx : x < R.shape.width a) (t : ℕ) :
    rooted R a t x =
      vacant (R.bits a) (2*t, x) (2*t+1, x) +
      vacant (R.bits a) (2*t+1, x) (2*t, (x+1) % R.shape.width a) := by
  simp only [rooted, hit, pair_zero_even hx, pair_zero_odd hx, vacant]

theorem rooted_T (ho : a % 2 = 1) (R : Rep) (t : ℕ) :
    rooted R a t (2 * R.shape.k) =
      vacant (R.bits a) (2*t, 2*R.shape.k) (2*t+1, 2*R.shape.k) +
      vacant (R.bits a) (2*t+1, 2*R.shape.k) (2*t, 0) := by
  have hw : R.shape.width a = 2 * R.shape.k + 1 := by rw [Layout.width, ho]
  rw [rooted_bits (by omega), hw, Nat.mod_self]

/-- At x = k-1 the second test is T to A_last, and the third is B₀ to T. -/
theorem odd_bits (hx : x < R.shape.k) :
    odd R x =
      vacant (R.bits 3) (2*R.shape.m, x) (2*R.shape.m, R.shape.k + x) +
      vacant (R.bits 3) (2*R.shape.m, x) (2*R.shape.m, R.shape.k + x + 1) +
      last R.shape.k x (vacant (R.bits 3) (2*R.shape.m, R.shape.k)
        (2*R.shape.m, 2 * R.shape.k)) := by
  simp only [odd, hit, top_A hx, top_B_next hx, top_B_zero, vacant]

theorem one_bits (R : Rep) (x : ℕ) : tail R 1 x = 0 := rfl

theorem two_bits (hx : x < R.shape.k) :
    tail R 2 x + hit (R.rowSet 2 (2 * R.shape.m)) x = 1 := by
  by_cases hd : x ∈ R.rowSet 2 (2 * R.shape.m)
  · simp only [tail, hit, mem_sdiff, hd]
    simp
  · simp only [tail, hit, mem_sdiff, mem_range, hx, hd]
    simp

/-- Bridge from the vector to the existing nonfinal predicate. -/
theorem rooted_pos (hx : x + 1 < R.shape.width a) :
    0 < rooted R a t x ↔
      ((2 * t, x) ∉ R.bits a ∧ (2 * t + 1, x) ∉ R.bits a) ∨
      ((2 * t + 1, x) ∉ R.bits a ∧ (2 * t, x + 1) ∉ R.bits a) := by
  have hw : x < R.shape.width a := by omega
  rw [rooted, Nat.add_pos_iff_pos_or_pos, hit_pos, hit_pos, pair_zero_even hw,
    pair_zero_odd hw, Nat.mod_eq_of_lt hx]

theorem folded_pos (hc : R.bits 0 ⊆ R.shape.cells 0) (he : R.edges 0)
    (hx : x < R.shape.k) :
    0 < folded R x ↔
      (2 * R.shape.m, x) ∉ R.bits 0 ∨ (2 * R.shape.m, R.shape.k + x) ∉ R.bits 0 := by
  have ha : x < R.shape.width 0 := by unfold Layout.width; omega
  have hb : R.shape.k + x < R.shape.width 0 := by unfold Layout.width; omega
  by_cases hd : x ∈ R.diameters
  · have h := (mem_sdiff.mp (forced_missing hc he hd).1).2
    rw [folded_selected hc he hd]
    exact iff_of_true (by decide) (.inl (mt mem_rowSet.mpr h))
  · have hd' : hit R.diameters x = 0 := if_neg hd
    simp only [folded, hd', Nat.sub_zero, Nat.add_pos_iff_pos_or_pos, hit_pos,
      missingLow, mem_sdiff, mem_range, mem_rowSet, ha, hb, true_and]

theorem tail_pos (ha : a < 4) (hc : R.bits a ⊆ R.shape.cells a) (he : R.edges a)
    (hx : x + 1 < R.shape.k) :
    0 < tail R a x ↔
      (a = 0 ∧ ((2 * R.shape.m, x) ∉ R.bits a ∨ (2 * R.shape.m, R.shape.k + x) ∉ R.bits a)) ∨
      (a = 2 ∧ (2 * R.shape.m, x) ∉ R.bits a) ∨
      (a = 3 ∧ (2 * R.shape.m, x) ∉ R.bits a ∧
        ((2 * R.shape.m, R.shape.k + x) ∉ R.bits a ∨
          (2 * R.shape.m, R.shape.k + x + 1) ∉ R.bits a)) := by
  have h : x < R.shape.k := by omega
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa [tail] using folded_pos hc he h
  · simp [tail]
  · simp [tail, h]
  · simp [tail, odd, last, hx.ne, top_A h, top_B_next h,
      and_or_left]

theorem pairs_pos (hx : x + 1 < R.shape.k) (a : ℕ) :
    0 < ∑ t ∈ range R.shape.m, pair R a t x ↔
    ∃ t ∈ range R.shape.m, ∃ y ∈ ({x, R.shape.k + x} : Finset ℕ),
      ((2 * t, y) ∉ R.bits a ∧ (2 * t + 1, y) ∉ R.bits a) ∨
      ((2 * t + 1, y) ∉ R.bits a ∧ (2 * t, y + 1) ∉ R.bits a) := by
  have ha : x + 1 < R.shape.width a := by unfold Layout.width; omega
  have hb : R.shape.k + x + 1 < R.shape.width a := by unfold Layout.width; omega
  rw [show (0 < ∑ t ∈ range R.shape.m, pair R a t x) ↔
      ∃ t ∈ range R.shape.m, 0 < pair R a t x from by
    constructor
    · intro hp
      by_contra hn
      push Not at hn
      exact hp.ne' (sum_eq_zero fun t ht ↦ Nat.eq_zero_of_le_zero (hn t ht))
    · exact sum_pos' (fun _ _ ↦ Nat.zero_le _)]
  simp [pair, last, hx.ne, rooted_pos ha, rooted_pos hb]

theorem countAt_pos (ha : a < 4) (hc : R.bits a ⊆ R.shape.cells a) (he : R.edges a)
    (hx : x + 1 < R.shape.k) : 0 < countAt R a x ↔ R.marked a x := by
  rw [countAt, Nat.add_pos_iff_pos_or_pos, pairs_pos hx, tail_pos ha hc he hx]

/-- Both inequalities with the same intermediate total. -/
theorem equation_one (ha : a < 4) (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (hd : R.deficits d a) :
    (R.marks a).card ≤ total R a ∧ total R a ≤ 2 * d + if a = 3 then 1 else 0 := by
  constructor
  · have hs : R.marks a ⊆ range R.shape.k := by
      intro x hx
      exact mem_range.mpr (by have := mem_range.mp (mem_filter.mp hx).1; omega)
    have h : ∀ x ∈ R.marks a, 1 ≤ countAt R a x := by
      intro x hx
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
      exact (countAt_pos ha hc he (by have := mem_range.mp h₁; omega)).mpr h₂
    exact le_trans (by simpa using sum_le_sum h)
      (sum_le_sum_of_subset (f := countAt R a) hs)
  · have h := (loss_iff ha hk hc he d).mp hd.1
    rw [total_eq ha hk hc he]
    split <;> omega

/-! Transport at the last occurrence of each source column. This is where the old
outgoing edge survives. The first occurrence of the duplicated column is handled
separately by the zero-column predicate. -/

theorem hit_congr {s u : Finset ℕ} {y : ℕ} (h : x ∈ s ↔ y ∈ u) :
    hit s x = hit u y := by simp only [hit, h]

theorem rooted_stretch (hi : i + 1 < R.shape.k) (hx : x < R.shape.width a) (t : ℕ) :
    rooted (R.stretch i) a t (lastPush R.shape.k i x) = rooted R a t x := by
  have hx' : lastPush R.shape.k i x < (R.stretch i).shape.width a :=
    (pull_lt_width hi (a % 2) _).mp (by rw [pull_last hi]; exact hx)
  unfold rooted
  apply congrArg₂ Nat.add
  · apply hit_congr
    rw [pair_zero_even hx', pair_zero_even hx, mem_stretch hi, mem_stretch hi, pull_last hi]
  · apply hit_congr
    rw [pair_zero_odd hx', pair_zero_odd hx, mem_stretch hi, mem_stretch hi, pull_last hi]
    change (_ ∧ (2*t, pull R.shape.k i ((lastPush R.shape.k i x + 1) %
      (2 * (R.shape.k + 1) + a % 2))) ∉ R.bits a) ↔ _
    rw [last_next hi (a % 2) hx]
    rfl

theorem last_band (hi : i + 1 < k) (hx : x < k) :
    k + 1 + lastPush k i x = lastPush k i (k + x) := by
  unfold lastPush
  split_ifs <;> omega

theorem last_T (hi : i + 1 < k) : 2 * (k + 1) = lastPush k i (2 * k) := by
  unfold lastPush
  split_ifs <;> omega

theorem last_charge (hi : i + 1 < k) (hx : x < k) (v : ℕ) :
    last (k + 1) (lastPush k i x) v = last k x v := by
  unfold last lastPush
  split_ifs <;> omega

theorem pair_move (hi : i + 1 < R.shape.k) (hx : x < R.shape.k) (a t : ℕ) :
    pair (R.stretch i) a t (lastPush R.shape.k i x) = pair R a t x := by
  have ha : x < R.shape.width a := by unfold Layout.width; omega
  have hb : R.shape.k + x < R.shape.width a := by unfold Layout.width; omega
  unfold pair
  change rooted (R.stretch i) a t _ +
    rooted (R.stretch i) a t (R.shape.k + 1 + lastPush R.shape.k i x) +
    last (R.shape.k + 1) (lastPush R.shape.k i x)
      (if a % 2 = 1 then rooted (R.stretch i) a t (2 * (R.shape.k + 1)) else 0) = _
  rw [rooted_stretch hi ha, last_band hi hx, rooted_stretch hi hb, last_charge hi hx,
    last_T hi]
  by_cases ho : a % 2 = 1
  · have ht : 2 * R.shape.k < R.shape.width a := by unfold Layout.width; omega
    rw [if_pos ho, if_pos ho, rooted_stretch hi ht]
  · rw [if_neg ho, if_neg ho]

theorem missing_move (hi : i + 1 < R.shape.k) (hx : x < R.shape.width 0) :
    hit (R.stretch i).missingLow (lastPush R.shape.k i x) = hit R.missingLow x := by
  have hx' : lastPush R.shape.k i x < (R.stretch i).shape.width 0 :=
    (pull_lt_width hi (0 % 2) _).mp (by rw [pull_last hi]; exact hx)
  apply hit_congr
  simp only [missingLow, mem_sdiff, mem_range, hx', hx, mem_rowSet, mem_stretch hi, pull_last hi]
  rfl

theorem folded_move (hi : i + 1 < R.shape.k) (hx : x < R.shape.k) :
    folded (R.stretch i) (lastPush R.shape.k i x) = folded R x := by
  have ha : x < R.shape.width 0 := by unfold Layout.width; omega
  have hb : R.shape.k + x < R.shape.width 0 := by unfold Layout.width; omega
  unfold folded
  rw [show (R.stretch i).shape.k = R.shape.k + 1 from rfl,
    last_band hi hx, missing_move hi ha, missing_move hi hb]
  apply congrArg (Nat.sub _)
  apply hit_congr
  rw [diameters, diameters, mem_rowSet, mem_rowSet, mem_stretch hi, pull_last hi]
  rfl

theorem odd_move (hi : i + 1 < R.shape.k) (hx : x < R.shape.k) :
    odd (R.stretch i) (lastPush R.shape.k i x) = odd R x := by
  have hx' : lastPush R.shape.k i x < (R.stretch i).shape.k :=
    (pull_lt_k hi _).mp (by rw [pull_last hi]; exact hx)
  have hb : pull R.shape.k i ((R.stretch i).shape.k + lastPush R.shape.k i x) =
      R.shape.k + x := by
    rw [show (R.stretch i).shape.k = R.shape.k + 1 from rfl, last_band hi hx, pull_last hi]
  have hy : pull R.shape.k i ((R.stretch i).shape.k + lastPush R.shape.k i x + 1) =
      R.shape.k + x + 1 := by
    change pull R.shape.k i (R.shape.k + 1 + lastPush R.shape.k i x + 1) = _
    unfold lastPush pull
    split_ifs <;> omega
  have hk : pull R.shape.k i (R.stretch i).shape.k = R.shape.k := by
    change pull R.shape.k i (R.shape.k + 1) = _
    unfold pull
    split_ifs <;> omega
  have ht : pull R.shape.k i (2 * (R.stretch i).shape.k) = 2 * R.shape.k := by
    rw [show (R.stretch i).shape.k = R.shape.k + 1 from rfl, last_T hi, pull_last hi]
  unfold odd
  apply congrArg₂ Nat.add
  · apply congrArg₂ Nat.add
    · apply hit_congr
      rw [top_A hx', top_A hx, mem_stretch hi, mem_stretch hi, pull_last hi, hb]
      rfl
    · apply hit_congr
      rw [top_B_next hx', top_B_next hx, mem_stretch hi, mem_stretch hi, pull_last hi, hy]
      rfl
  · have h : hit (R.stretch i).topZeros (R.stretch i).shape.k = hit R.topZeros R.shape.k := by
      apply hit_congr
      rw [top_B_zero, top_B_zero, mem_stretch hi, mem_stretch hi, hk, ht]
      rfl
    rw [h]
    exact last_charge hi hx _

theorem tail_move (ha : a < 4) (hi : i + 1 < R.shape.k) (hx : x < R.shape.k) :
    tail (R.stretch i) a (lastPush R.shape.k i x) = tail R a x := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl
  · exact folded_move hi hx
  · rfl
  · have hx' : lastPush R.shape.k i x < (R.stretch i).shape.k :=
      (pull_lt_k hi _).mp (by rw [pull_last hi]; exact hx)
    simp only [tail, OfNat.ofNat_ne_zero, ↓reduceIte]
    apply hit_congr
    rw [mem_sdiff, mem_sdiff, mem_range, mem_range, mem_rowSet, mem_rowSet,
      mem_stretch hi, pull_last hi, and_iff_right hx', and_iff_right hx]
    rfl
  · exact odd_move hi hx

theorem countAt_move (ha : a < 4) (hi : i + 1 < R.shape.k) (hx : x < R.shape.k) :
    countAt (R.stretch i) a (lastPush R.shape.k i x) = countAt R a x := by
  unfold countAt
  rw [tail_move ha hi hx]
  exact congrArg (· + _) (sum_congr rfl fun t _ ↦ pair_move hi hx a t)

theorem zero_count (ha : a < 4) (hf : R.InShape a) (he : R.edges a) (hi : R.ZeroCol a i) :
    countAt R a i = 0 :=
  Nat.eq_zero_of_not_pos (mt (countAt_pos ha (HSum.bits_subset hf) he hi.1).mp hi.2)

theorem zero_parts (ha : a < 4) (hf : R.InShape a) (he : R.edges a) (hi : R.ZeroCol a i) :
    (∀ t < R.shape.m, pair R a t i = 0) ∧ tail R a i = 0 := by
  have h := zero_count ha hf he hi
  rw [countAt, Nat.add_eq_zero_iff, sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at h
  simpa only [mem_range] using h

/-- Each new position is either the first copy at i or the last occurrence
of its projected position. This includes the final column. -/
theorem pull_cases (hi : i + 1 < k) (hx : x < k + 1) :
    (x = i ∧ pull k i x = i) ∨ lastPush k i (pull k i x) = x := by
  unfold lastPush pull
  split_ifs <;> omega

theorem parts_pull (ha : a < 4) (hf : R.InShape a) (he : R.edges a) (hi : R.ZeroCol a i)
    (hx : x < R.shape.k + 1) :
    (∀ t < R.shape.m, pair (R.stretch i) a t x = pair R a t (pull R.shape.k i x)) ∧
    tail (R.stretch i) a x = tail R a (pull R.shape.k i x) := by
  have hk := hi.1
  have hy := (pull_lt_k hk x).mpr hx
  rcases pull_cases hk hx with ⟨rfl, hp⟩ | hp
  · rw [hp]
    have h := zero_parts ha hf he hi
    have h' := zero_parts ha (hf.stretch hk) (stretch_edges hk he) (stretch_zero hi).1
    exact ⟨fun t ht ↦ (h'.1 t ht).trans (h.1 t ht).symm, h'.2.trans h.2.symm⟩
  · exact ⟨fun t _ ↦ by simpa only [hp] using pair_move hk hy a t,
      by simpa only [hp] using tail_move ha hk hy⟩

/-- Pointwise vector transport for every new column. -/
theorem countAt_pull (ha : a < 4) (hf : R.InShape a) (he : R.edges a) (hi : R.ZeroCol a i)
    (hx : x < R.shape.k + 1) :
    countAt (R.stretch i) a x = countAt R a (pull R.shape.k i x) := by
  obtain ⟨hp, ht⟩ := parts_pull ha hf he hi hx
  exact congrArg₂ Nat.add (sum_congr rfl fun t h ↦ hp t (mem_range.mp h)) ht

theorem shift_index (i : ℕ) (hx : x < k) :
    shift i x < k + 1 ∧ pull k i (shift i x) = x := by
  unfold shift pull
  split_ifs <;> omega

/-- Use exactly the order embedding of the existing nonfinal support theorem.
The only skipped column has count zero, and the source count is zero as well. -/
theorem countAt_stretch (ha : a < 4) (hf : R.InShape a) (he : R.edges a) (hi : R.ZeroCol a i) :
    StrictMono (shift i) ∧
    (∀ x < R.shape.k, countAt (R.stretch i) a (shift i x) = countAt R a x) ∧
    countAt (R.stretch i) a i = 0 ∧ countAt (R.stretch i) a (i + 1) = 0 := by
  have hk := hi.1
  have hzero {j : ℕ} (hz : (R.stretch i).ZeroCol a j) :=
    zero_count ha (hf.stretch hk) (stretch_edges hk he) hz
  refine ⟨shift_strict i, ?_, hzero (stretch_zero hi).1, hzero (stretch_zero hi).2⟩
  intro x hx
  obtain ⟨h₁, h₂⟩ := shift_index i hx
  rw [countAt_pull ha hf he hi h₁, h₂]

theorem contract_data (ha : a < 4) (hf : R.InShape a) (he : R.edges a)
    (hi : R.ZeroCol a i) (hj : R.ZeroCol a (i + 1)) :
    (R.contract i).stretch i = R ∧ (R.contract i).InShape a ∧
    (R.contract i).edges a ∧ (R.contract i).ZeroCol a i := by
  have hb := stretch_contract ha hf he hi hj
  have hk : i + 1 < (R.contract i).shape.k := by
    change i + 1 < R.shape.k - 1
    have := hj.1
    omega
  have hf' := inShape_of_stretch hk (a := a) (by rw [hb]; exact hf)
  have he' := edges_of_stretch hk (a := a) (by rw [hb]; exact he)
  have hi' := zero_of_stretch hk (a := a) (by rw [hb]; exact hj)
  exact ⟨hb, hf', he', hi'⟩

/-- The two unmarked columns in a legal wider rectangle permit deletion.
Every old column, including the last, projects to its count after contraction. -/
theorem countAt_contract (ha : a < 4) (hf : R.InShape a) (he : R.edges a)
    (hi : R.ZeroCol a i) (hj : R.ZeroCol a (i + 1)) :
    (∀ x < R.shape.k, countAt R a x =
      countAt (R.contract i) a (pull (R.shape.k - 1) i x)) ∧
    (∀ x < R.shape.k - 1, countAt (R.contract i) a x = countAt R a (shift i x)) ∧
    countAt (R.contract i) a i = 0 := by
  obtain ⟨hb, hf', he', hi'⟩ := contract_data ha hf he hi hj
  refine ⟨?_, ?_, zero_count ha hf' he' hi'⟩
  · intro x hx
    have hx' : x < (R.contract i).shape.k + 1 := by
      change x < R.shape.k - 1 + 1
      omega
    have h := countAt_pull ha hf' he' hi' hx'
    rw [hb] at h
    exact h
  · intro x hx
    have h := (countAt_stretch ha hf' he' hi').2.1 x hx
    rw [hb] at h
    exact h.symm

/-- The extra zero column is the only position omitted by shift. -/
theorem shift_range (hi : i + 1 < k) :
    range (k + 1) = insert (i + 1) ((range k).image (shift i)) ∧
    i + 1 ∉ (range k).image (shift i) := by
  constructor
  · ext y
    rw [mem_range, mem_insert, mem_image]
    constructor
    · intro hy
      by_cases h : y ≤ i
      · exact .inr ⟨y, mem_range.mpr (by omega), if_pos h⟩
      by_cases he : y = i + 1
      · exact .inl he
      · exact .inr ⟨y - 1, mem_range.mpr (by omega), by unfold shift; split <;> omega⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · omega
      · exact (shift_index i (mem_range.mp hx)).1
  · intro h
    obtain ⟨x, _, h⟩ := mem_image.mp h
    unfold shift at h
    split at h <;> omega

theorem total_stretch (ha : a < 4) (hf : R.InShape a) (he : R.edges a)
    (hi : R.ZeroCol a i) : total (R.stretch i) a = total R a := by
  obtain ⟨hs, h, _, hz⟩ := countAt_stretch ha hf he hi
  obtain ⟨hr, hn⟩ := shift_range hi.1
  unfold total
  rw [show (R.stretch i).shape.k = R.shape.k + 1 from rfl, hr, sum_insert hn, hz,
    zero_add, sum_image hs.injective.injOn]
  exact sum_congr rfl fun x hx ↦ h x (mem_range.mp hx)

theorem total_contract (ha : a < 4) (hf : R.InShape a) (he : R.edges a)
    (hi : R.ZeroCol a i) (hj : R.ZeroCol a (i + 1)) :
    total (R.contract i) a = total R a := by
  obtain ⟨hb, hf', he', hi'⟩ := contract_data ha hf he hi hj
  exact (total_stretch ha hf' he' hi').symm.trans (congrArg (fun S ↦ total S a) hb)

end P66.PaperMarks
