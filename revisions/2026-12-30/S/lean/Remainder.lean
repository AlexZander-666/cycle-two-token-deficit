import Pair

/-!
# Remainder rows and total capacity

The last two rows at residue zero are kept distinct, including all four diameter neighbours.
The single odd top row at residue three is tested in physical coordinates by the step k.
-/

namespace P66.Rep

open Finset

variable {R : Rep} {a j x : ℕ}

/-- Positions selected in a row. -/
def rowSet (R : Rep) (a j : ℕ) : Finset ℕ :=
  ((R.bits a).filter fun z ↦ z.1 = j).image Prod.snd

@[simp] theorem mem_rowSet : x ∈ R.rowSet a j ↔ (j, x) ∈ R.bits a := by
  simp [rowSet]

theorem card_rowSet (R : Rep) (a j : ℕ) :
    (R.rowSet a j).card = ((R.bits a).filter fun z ↦ z.1 = j).card := by
  apply card_image_of_injOn
  intro u hu v hv e
  exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) e

theorem rowSet_subset (hc : R.bits a ⊆ R.shape.cells a) (j : ℕ) :
    R.rowSet a j ⊆ range (R.shape.width a) :=
  fun _ h ↦ mem_range.mpr (cell_width hc (mem_rowSet.mp h))

theorem diameter_subset (hc : R.bits a ⊆ R.shape.cells a) :
    R.rowSet a (R.shape.longRows a) ⊆ range R.shape.k := by
  intro x hx
  have hm := hc (mem_rowSet.mp hx)
  rw [Layout.cells, mem_union] at hm
  rcases hm with h | h
  · simpa using (mem_product.mp h).1
  · split at h
    · exact (mem_product.mp h).2
    · simp at h

/-- The tail consists of all selected cells after the ordinary pairs. -/
def tailBits (R : Rep) (a : ℕ) : Finset (ℕ × ℕ) :=
  (R.bits a).filter fun z ↦ 2 * R.shape.m ≤ z.1

def tailCap (R : Rep) (a : ℕ) : ℕ :=
  if a = 0 then R.shape.width a else if a = 1 then 0 else R.shape.k

theorem cell_height (hc : R.bits a ⊆ R.shape.cells a) (hx : (j, x) ∈ R.bits a) :
    j < R.shape.longRows a ∨ (a % 2 = 0 ∧ j = R.shape.longRows a) := by
  have h := hc hx
  rw [Layout.cells, mem_union] at h
  rcases h with h | h
  · exact Or.inl (mem_range.mp (mem_product.mp h).1)
  · split at h
    · exact Or.inr ⟨by assumption, mem_singleton.mp (mem_product.mp h).1⟩
    · simp at h

theorem tail_zero (hc : R.bits 0 ⊆ R.shape.cells 0) :
    (R.tailBits 0).card = (R.rowSet 0 (2 * R.shape.m)).card +
      (R.rowSet 0 (2 * R.shape.m + 1)).card := by
  have h : R.tailBits 0 = (R.bits 0).filter
      (fun z ↦ z.1 = 2 * R.shape.m ∨ z.1 = 2 * R.shape.m + 1) := by
    ext ⟨j, x⟩
    simp only [tailBits, mem_filter]
    apply and_congr_right
    intro hx
    have hb := cell_height hc hx
    simp [Layout.longRows] at hb
    omega
  rw [h, filter_or, card_union_of_disjoint, card_rowSet, card_rowSet]
  rw [disjoint_left]
  intro z h₁ h₂
  have he := (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
  omega

theorem tail_one (hc : R.bits 1 ⊆ R.shape.cells 1) : R.tailBits 1 = ∅ := by
  ext ⟨j, x⟩
  simp only [tailBits, mem_filter, notMem_empty, iff_false]
  rintro ⟨hx, hj⟩
  have hb := cell_height hc hx
  simp [Layout.longRows] at hb
  exact Nat.not_lt.mpr hj hb

theorem tail_two_three (ha : a = 2 ∨ a = 3) (hc : R.bits a ⊆ R.shape.cells a) :
    (R.tailBits a).card = (R.rowSet a (2 * R.shape.m)).card := by
  rw [card_rowSet]
  congr 1
  ext ⟨j, x⟩
  simp only [tailBits, mem_filter]
  apply and_congr_right
  intro hx
  have hb := cell_height hc hx
  rcases ha with rfl | rfl <;> simp [Layout.longRows] at hb <;> omega

/-- The omitted low positions, including those forced by the diameter choices. -/
def missingLow (R : Rep) : Finset ℕ := range (R.shape.width 0) \ R.rowSet 0 (2 * R.shape.m)

def diameters (R : Rep) : Finset ℕ := R.rowSet 0 (2 * R.shape.m + 1)

theorem diameter_bound (hc : R.bits 0 ⊆ R.shape.cells 0) :
    R.diameters ⊆ range R.shape.k := by
  simpa [diameters, Layout.longRows] using diameter_subset hc

theorem forced_missing (hc : R.bits 0 ⊆ R.shape.cells 0) (he : R.edges 0)
    (hx : x ∈ R.diameters) : x ∈ R.missingLow ∧ R.shape.k + x ∈ R.missingLow := by
  have hm := diameter_bound hc hx
  have hb := mem_range.mp hm
  have h := he.2.1 ⟨rfl, by simp [Layout.longRows]⟩ x hm
  simp [Layout.longRows] at h
  obtain ⟨h₁, h₂, _⟩ := h (mem_rowSet.mp hx)
  simp only [missingLow, mem_sdiff, mem_rowSet, mem_range, Layout.width]
  exact ⟨⟨by omega, h₁⟩, ⟨by omega, h₂⟩⟩

theorem twice_diameters_le (hc : R.bits 0 ⊆ R.shape.cells 0) (he : R.edges 0) :
    2 * R.diameters.card ≤ R.missingLow.card := by
  let f := fun x ↦ R.shape.k + x
  have hd : Disjoint R.diameters (R.diameters.image f) := by
    rw [disjoint_left]
    intro y hy hm
    have hb := mem_range.mp (diameter_bound hc hy)
    obtain ⟨x, _, rfl⟩ := mem_image.mp hm
    unfold f at hb
    omega
  have hs : R.diameters ∪ R.diameters.image f ⊆ R.missingLow := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · exact (forced_missing hc he h).1
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact (forced_missing hc he hx).2
  have h := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_of_injOn (fun _ _ _ _ e ↦ Nat.add_left_cancel e)] at h
  omega

theorem zero_defect (hc : R.bits 0 ⊆ R.shape.cells 0) (he : R.edges 0) :
    (R.tailBits 0).card ≤ R.shape.width 0 ∧
      ∀ e, (R.tailBits 0).card + e = R.shape.width 0 →
        R.missingLow.card = e + R.diameters.card ∧ R.diameters.card ≤ e ∧
        R.missingLow.card ≤ 2 * e := by
  have h₁ : R.missingLow.card + (R.rowSet 0 (2 * R.shape.m)).card = R.shape.width 0 := by
    rw [missingLow, card_sdiff_add_card_eq_card (rowSet_subset hc _), card_range]
  have h₂ := twice_diameters_le hc he
  have h₃ := tail_zero hc
  change _ = _ + R.diameters.card at h₃
  exact ⟨by omega, fun _ _ ↦ by omega⟩

/-- At residue two the tail loss is exactly the number of forgotten diameter positions. -/
theorem tail_two_defect (hc : R.bits 2 ⊆ R.shape.cells 2) :
    (R.tailBits 2).card + (range R.shape.k \ R.rowSet 2 (2 * R.shape.m)).card = R.shape.k := by
  have h : R.rowSet 2 (2 * R.shape.m) ⊆ range R.shape.k := by
    simpa [Layout.longRows] using diameter_subset hc
  rw [tail_two_three (Or.inl rfl) hc, Nat.add_comm, card_sdiff_add_card_eq_card h, card_range]

/-- The selected odd top row in physical coordinates. -/
def topSet (R : Rep) : Finset ℕ := R.rowSet 3 (2 * R.shape.m)

def topIncoming (R : Rep) : Finset ℕ :=
  (range (R.shape.width 3)).filter fun x ↦ (x + R.shape.k) % R.shape.width 3 ∈ R.topSet

def topZeros (R : Rep) : Finset ℕ :=
  range (R.shape.width 3) \ (R.topSet ∪ R.topIncoming)

theorem mem_topZeros :
    x ∈ R.topZeros ↔ x < R.shape.width 3 ∧ (2 * R.shape.m, x) ∉ R.bits 3 ∧
      (2 * R.shape.m, (x + R.shape.k) % R.shape.width 3) ∉ R.bits 3 := by
  by_cases h : x < R.shape.width 3 <;> simp [topZeros, topIncoming, topSet, h]

theorem top_width (R : Rep) : R.shape.width 3 = 2 * R.shape.k + 1 := by
  simp [Layout.width]

/-- Adding k+1 undoes the odd top step by k, on either side of the seam. -/
theorem top_step_inv (hx : x < R.shape.width 3) :
    ((x + R.shape.k) % R.shape.width 3 + (R.shape.k + 1)) % R.shape.width 3 = x ∧
    ((x + (R.shape.k + 1)) % R.shape.width 3 + R.shape.k) % R.shape.width 3 = x := by
  have h := top_width R
  rw [Nat.mod_add_mod, Nat.mod_add_mod,
    show x + R.shape.k + (R.shape.k + 1) = x + R.shape.width 3 by omega,
    show x + (R.shape.k + 1) + R.shape.k = x + R.shape.width 3 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  exact ⟨rfl, rfl⟩

theorem topIncoming_card (hc : R.bits 3 ⊆ R.shape.cells 3) :
    R.topIncoming.card = R.topSet.card := by
  have hp : 0 < R.shape.width 3 := by rw [top_width]; omega
  refine card_bij' (fun x _ ↦ (x + R.shape.k) % R.shape.width 3)
    (fun x _ ↦ (x + (R.shape.k + 1)) % R.shape.width 3) ?_ ?_ ?_ ?_
  · exact fun x hx ↦ (mem_filter.mp hx).2
  · intro x hx
    have h := mem_range.mp (rowSet_subset hc _ hx)
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    rw [(top_step_inv h).2]
    exact hx
  · exact fun _ hx ↦ (top_step_inv (mem_range.mp (mem_filter.mp hx).1)).1
  · exact fun _ hx ↦ (top_step_inv (mem_range.mp (rowSet_subset hc _ hx))).2

theorem top_balance (hc : R.bits 3 ⊆ R.shape.cells 3) (he : R.edges 3) :
    R.topZeros.card + 2 * (R.tailBits 3).card = 2 * R.shape.k + 1 := by
  have hd : Disjoint R.topSet R.topIncoming := by
    rw [disjoint_left]
    intro x hx hy
    have hl : R.shape.longRows 3 - 1 = 2 * R.shape.m := by simp [Layout.longRows]
    have h' := he.2.2 rfl x (mem_filter.mp hy).1
    rw [hl] at h'
    exact h' (mem_rowSet.mp hx) (mem_rowSet.mp (mem_filter.mp hy).2)
  have hs : R.topSet ∪ R.topIncoming ⊆ range (R.shape.width 3) := by
    exact union_subset (rowSet_subset hc _) (filter_subset _ _)
  have h := card_sdiff_add_card_eq_card hs
  rw [card_union_of_disjoint hd, topIncoming_card hc, card_range, top_width] at h
  rw [tail_two_three (Or.inr rfl) hc, two_mul]
  exact h

theorem top_defect (hc : R.bits 3 ⊆ R.shape.cells 3) (he : R.edges 3) (e : ℕ) :
    (R.tailBits 3).card + e = R.shape.k ↔ R.topZeros.card = 2 * e + 1 := by
  have h := top_balance hc he
  omega

theorem tail_capacity (ha : a < 4) (hc : R.bits a ⊆ R.shape.cells a) (he : R.edges a) :
    (R.tailBits a).card ≤ R.tailCap a := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact (zero_defect hc he).1
  · rw [tail_one hc, card_empty]
    exact Nat.zero_le _
  · have h := tail_two_defect hc
    change _ ≤ R.shape.k
    omega
  · have h := top_balance hc he
    change _ ≤ R.shape.k
    omega

/-- Partitioning by floor(row/2) accounts for each selected cell exactly once. -/
theorem bits_partition (R : Rep) (a : ℕ) :
    (∑ i ∈ range R.shape.m, (R.pairBits a i).card) + (R.tailBits a).card = (R.bits a).card := by
  unfold pairBits
  rw [sum_card_fiberwise_eq_card_filter (R.bits a) (range R.shape.m) (fun z ↦ z.1 / 2)]
  have h : R.tailBits a = (R.bits a).filter (fun z ↦ z.1 / 2 ∉ range R.shape.m) := by
    ext z
    simp only [tailBits, mem_filter]
    apply and_congr_right
    intro _
    rw [mem_range]
    omega
  rw [h]
  exact card_filter_add_card_filter_not _

theorem ordinary_capacity (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) :
    (∑ i ∈ range R.shape.m, (R.pairBits a i).card) ≤ R.shape.m * R.shape.width a := by
  have h : ∀ i ∈ range R.shape.m, (R.pairBits a i).card ≤ R.shape.width a :=
    fun _ hi ↦ pair_capacity hk hc he (mem_range.mp hi)
  simpa using sum_le_sum h

theorem bits_capacity (ha : a < 4) (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) : (R.bits a).card ≤ R.shape.capacity a := by
  rw [← bits_partition]
  exact Nat.add_le_add (ordinary_capacity hk hc he) (tail_capacity ha hc he)

def pairLoss (R : Rep) (a i : ℕ) : ℕ := R.shape.width a - (R.pairBits a i).card

def tailLoss (R : Rep) (a : ℕ) : ℕ := R.tailCap a - (R.tailBits a).card

/-- Exact conversion of an overall size condition into additive local losses. -/
theorem loss_iff (ha : a < 4) (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (d : ℕ) :
    (R.bits a).card + d = R.shape.capacity a ↔
      (∑ i ∈ range R.shape.m, R.pairLoss a i) + R.tailLoss a = d := by
  have h₁ := ordinary_capacity hk hc he
  have h₂ := tail_capacity ha hc he
  have h₃ := bits_partition R a
  have h₄ : ∀ i ∈ range R.shape.m, (R.pairBits a i).card ≤ R.shape.width a :=
    fun _ hi ↦ pair_capacity hk hc he (mem_range.mp hi)
  have h₅ : R.shape.capacity a = R.shape.m * R.shape.width a + R.tailCap a := rfl
  unfold pairLoss tailLoss
  rw [h₅, sum_tsub_distrib _ h₄, sum_const, card_range, smul_eq_mul]
  omega

end P66.Rep
