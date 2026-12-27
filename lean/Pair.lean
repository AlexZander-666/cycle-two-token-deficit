import Representative
import RingWord

/-!
# Ordinary layer pairs in the layout model

A physical column x occupies bits 2x, 2x+1 of the rooted cycle for its ordinary pair.
The last high bit sees the first low bit. All statements use the actual selected cells.
-/

namespace P66.Rep

open Finset RingWord

variable {R : Rep} {a i : ℕ}

/-- The cells selected in one ordinary pair. -/
def pairBits (R : Rep) (a i : ℕ) : Finset (ℕ × ℕ) :=
  (R.bits a).filter fun z ↦ z.1 / 2 = i

/-- The binary cycle read from the two actual rows. -/
def pairWord (R : Rep) (a i : ℕ) : Fin (2 * R.shape.width a) → Bool :=
  fun t ↦ decide ((2 * i + t.val % 2, t.val / 2) ∈ R.bits a)

/-- Strictly positive width for a nonempty column layout. -/
theorem width_pos (a : ℕ) (hk : 1 ≤ R.shape.k) : 0 < R.shape.width a := by
  unfold Layout.width
  omega

theorem cell_width {j x : ℕ} (hc : R.bits a ⊆ R.shape.cells a)
    (hm : (j, x) ∈ R.bits a) : x < R.shape.width a := by
  have h := hc hm
  rw [Layout.cells, mem_union] at h
  rcases h with h | h
  · exact mem_range.mp (mem_product.mp h).2
  split at h
  · have hx := mem_range.mp (mem_product.mp h).2
    unfold Layout.width
    omega
  · simp at h

section Cycle

variable [NeZero (2 * R.shape.width a)]

theorem pair_read_low (i x : ℕ) (hx : x < R.shape.width a) :
    RingWord.read (R.pairWord a i) (2 * x) = decide ((2 * i, x) ∈ R.bits a) := by
  have ht : 2 * x < 2 * R.shape.width a := by omega
  simp [RingWord.read, pairWord, Nat.mod_eq_of_lt ht]

theorem pair_read_high (i x : ℕ) (hx : x < R.shape.width a) :
    RingWord.read (R.pairWord a i) (2 * x + 1) = decide ((2 * i + 1, x) ∈ R.bits a) := by
  have ht : 2 * x + 1 < 2 * R.shape.width a := by omega
  have h₁ : (2 * x + 1) % 2 = 1 := by omega
  have h₂ : (2 * x + 1) / 2 = x := by omega
  simp only [RingWord.read, pairWord, Nat.mod_eq_of_lt ht, h₁, h₂]

theorem pair_read_next (i x : ℕ) :
    RingWord.read (R.pairWord a i) (2 * x + 1 + 1) =
      decide ((2 * i, (x + 1) % R.shape.width a) ∈ R.bits a) := by
  rw [show 2 * x + 1 + 1 = 2 * (x + 1) by omega]
  simp [RingWord.read, pairWord, Nat.mul_mod_mul_left]

theorem pair_no11 (he : R.edges a) (hi : i < R.shape.m) : No11 (R.pairWord a i) := by
  have hj : 2 * i ∈ range (R.shape.longRows a - 1) := by
    rw [mem_range, Layout.longRows]
    omega
  intro t ht
  let x := t / 2
  have hx : x < R.shape.width a := by unfold x; omega
  have h := he.1 (2 * i) hj x (mem_range.mpr hx)
  have hp : t = 2 * x ∨ t = 2 * x + 1 := by unfold x; omega
  rcases hp with hp | hp
  · rw [hp, pair_read_low i x hx, pair_read_high i x hx, decide_eq_true_eq,
      decide_eq_false_iff_not]
    exact fun h₁ h₂ ↦ (h h₂).1 h₁
  · rw [hp, pair_read_high i x hx, pair_read_next i x, decide_eq_true_eq,
      decide_eq_false_iff_not]
    exact fun h₁ ↦ (h h₁).2

theorem pair_weight (hc : R.bits a ⊆ R.shape.cells a) (i : ℕ) :
    weight (R.pairWord a i) = (R.pairBits a i).card := by
  rw [weight_card]
  refine card_bij (fun t _ ↦ (2 * i + t.val % 2, t.val / 2)) ?_ ?_ ?_
  · intro t ht
    have h := of_decide_eq_true (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨h, by dsimp; omega⟩
  · intro t _ u _ h
    rw [Prod.mk.injEq] at h
    apply Fin.ext
    omega
  · rintro ⟨j, x⟩ hz
    obtain ⟨hm, hj⟩ := mem_filter.mp hz
    change j / 2 = i at hj
    have hx := cell_width hc hm
    let t : Fin (2 * R.shape.width a) := ⟨2 * x + j % 2, by omega⟩
    have ht : (2 * i + t.val % 2, t.val / 2) = (j, x) := by
      dsimp [t]
      congr 1 <;> omega
    refine ⟨t, mem_filter.mpr ⟨mem_univ _, ?_⟩, ht⟩
    change decide ((2 * i + t.val % 2, t.val / 2) ∈ R.bits a) = true
    rw [ht, decide_eq_true_eq]
    exact hm

end Cycle

/-- Vacancy edges indexed by their initial bit, defined directly from physical cells. -/
def pairZeros (R : Rep) (a i : ℕ) : Finset ℕ :=
  (range (2 * R.shape.width a)).filter fun t ↦
    if t % 2 = 0 then (2 * i, t / 2) ∉ R.bits a ∧ (2 * i + 1, t / 2) ∉ R.bits a
    else (2 * i + 1, t / 2) ∉ R.bits a ∧
      (2 * i, (t / 2 + 1) % R.shape.width a) ∉ R.bits a

theorem pair_zero_even {x : ℕ} (hx : x < R.shape.width a) :
    2 * x ∈ R.pairZeros a i ↔ (2 * i, x) ∉ R.bits a ∧ (2 * i + 1, x) ∉ R.bits a := by
  simp [pairZeros, hx]

theorem pair_zero_odd {x : ℕ} (hx : x < R.shape.width a) :
    2 * x + 1 ∈ R.pairZeros a i ↔
      (2 * i + 1, x) ∉ R.bits a ∧ (2 * i, (x + 1) % R.shape.width a) ∉ R.bits a := by
  have h₁ : (2 * x + 1) % 2 = 1 := by omega
  have h₂ : (2 * x + 1) / 2 = x := by omega
  have h₃ : 2 * x + 1 < 2 * R.shape.width a := by omega
  simp only [pairZeros, mem_filter, mem_range, h₁, h₂, h₃, one_ne_zero, if_false, true_and]

theorem pair_zeros_eq [NeZero (2 * R.shape.width a)] (i : ℕ) :
    R.pairZeros a i = (encode (R.pairWord a i)).z.toFinset := by
  ext t
  rw [List.mem_toFinset, mark_iff]
  by_cases ht : t < 2 * R.shape.width a
  · let x := t / 2
    have hx : x < R.shape.width a := by unfold x; omega
    have hp : t = 2 * x ∨ t = 2 * x + 1 := by unfold x; omega
    rw [and_iff_right ht]
    rcases hp with hp | hp
    · rw [hp, pair_zero_even hx, pair_read_low i x hx, pair_read_high i x hx]
      simp
    · rw [hp, pair_zero_odd hx, pair_read_high i x hx, pair_read_next i x]
      simp
  · simp [pairZeros, ht]

/-- Exact vacancy count for the full cycle, including the edge crossing the seam. -/
theorem pair_balance (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (hi : i < R.shape.m) :
    (R.pairZeros a i).card + 2 * (R.pairBits a i).card = 2 * R.shape.width a := by
  have hp := width_pos a hk
  let : NeZero (2 * R.shape.width a) := ⟨by omega⟩
  have hn := pair_no11 he hi
  rw [pair_zeros_eq, List.toFinset_card_of_nodup (valid_encode hn).sorted.nodup,
    ← pair_weight hc]
  exact vacancy_count hn

theorem pair_capacity (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (hi : i < R.shape.m) :
    ((R.bits a).filter fun z ↦ z.1 / 2 = i).card ≤ R.shape.width a := by
  have h := pair_balance hk hc he hi
  unfold pairBits at h
  omega

theorem pair_defect (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (hi : i < R.shape.m) (e : ℕ) :
    (R.pairBits a i).card + e = R.shape.width a ↔ (R.pairZeros a i).card = 2 * e := by
  have h := pair_balance hk hc he hi
  omega

def rowFull (R : Rep) (a j : ℕ) : Prop :=
  ∀ x < R.shape.width a, (j, x) ∈ R.bits a

theorem row_le_pair {j : ℕ} (hj : j / 2 = i) (h : R.rowFull a j) :
    R.shape.width a ≤ (R.pairBits a i).card := by
  rw [← card_range (R.shape.width a)]
  apply card_le_card_of_injOn (fun x ↦ (j, x))
  · exact fun x hx ↦ mem_filter.mpr ⟨h x (mem_range.mp hx), hj⟩
  · exact fun _ _ _ _ e ↦ congrArg Prod.snd e

/-- Equality forces an entire side, and conversely one entire side attains capacity. -/
theorem pair_full_iff (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (hi : i < R.shape.m) :
    ((R.bits a).filter fun z ↦ z.1 / 2 = i).card = R.shape.width a ↔
      R.rowFull a (2 * i) ∨ R.rowFull a (2 * i + 1) := by
  have hp := width_pos a hk
  let : NeZero (2 * R.shape.width a) := ⟨by omega⟩
  constructor
  · intro hf
    have hw := (pair_weight hc i).trans hf
    have hs := full_sides (pair_no11 he hi) rfl hw
    cases hb : RingWord.read (R.pairWord a i) 0 with
    | true =>
      left
      intro x hx
      have h := (hs x hx).1.trans hb
      rwa [pair_read_low i x hx, decide_eq_true_eq] at h
    | false =>
      right
      intro x hx
      have h := (hs x hx).2
      rw [pair_read_high i x hx, hb, Bool.not_false, decide_eq_true_eq] at h
      exact h
  · intro hf
    refine Nat.le_antisymm (pair_capacity hk hc he hi) ?_
    rcases hf with h | h
    · exact row_le_pair (by omega) h
    · exact row_le_pair (by omega) h

theorem pair_sides_exclusive (hk : 1 ≤ R.shape.k) (he : R.edges a) (hi : i < R.shape.m) :
    R.rowFull a (2 * i) → ¬R.rowFull a (2 * i + 1) := by
  intro h₁ h₂
  have hj : 2 * i ∈ range (R.shape.longRows a - 1) := by
    rw [mem_range, Layout.longRows]
    omega
  have hp := width_pos a hk
  exact (he.1 _ hj 0 (mem_range.mpr hp) (h₂ 0 hp)).1 (h₁ 0 hp)

/-- A full upper row cannot be followed by a full lower row at the next ordinary pair. -/
theorem pair_no_high_low (hk : 1 ≤ R.shape.k) (he : R.edges a) (hi : i + 1 < R.shape.m) :
    R.rowFull a (2 * i + 1) → ¬R.rowFull a (2 * (i + 1)) := by
  intro h₁ h₂
  have hj : 2 * i + 1 ∈ range (R.shape.longRows a - 1) := by
    rw [mem_range, Layout.longRows]
    omega
  have hp := width_pos a hk
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega] at h₂
  exact (he.1 _ hj 0 (mem_range.mpr hp) (h₂ 0 hp)).1 (h₁ 0 hp)

end P66.Rep
