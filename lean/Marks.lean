import Remainder

/-!
# Accounting for non-seam marks

Each horizontal certificate is projected to a single column. Overlaps only lower the
number of distinct marks. The proof works before compression and requires no separation.
-/

namespace P66.Rep

open Finset

variable {R : Rep} {a d i t x : ℕ}

/-- Projection of the ordinary vacancy edges onto paired columns. -/
def pairColumns (R : Rep) (a t : ℕ) : Finset ℕ :=
  (R.pairZeros a t).image fun z ↦ z / 2 % R.shape.k

/-- On the odd top an edge from B(i+1) to A(i) marks i, as does A(i) to B(i). -/
def topColumn (R : Rep) (x : ℕ) : ℕ :=
  if x < R.shape.k then x else x - (R.shape.k + 1)

/-- A superset of the column marks contributed by the remainder. -/
def tailColumns (R : Rep) (a : ℕ) : Finset ℕ :=
  if a = 0 then R.missingLow.image fun x ↦ x % R.shape.k
  else if a = 2 then range R.shape.k \ R.rowSet 2 (2 * R.shape.m)
  else if a = 3 then R.topZeros.image R.topColumn
  else ∅

theorem pair_column (hi : i < R.shape.k - 1) (hx : x ∈ ({i, R.shape.k + i} : Finset ℕ))
    (hz : ((2 * t, x) ∉ R.bits a ∧ (2 * t + 1, x) ∉ R.bits a) ∨
      ((2 * t + 1, x) ∉ R.bits a ∧ (2 * t, x + 1) ∉ R.bits a)) :
    i ∈ R.pairColumns a t := by
  rw [mem_insert, mem_singleton] at hx
  have hi' : i < R.shape.k := by omega
  have hn : x + 1 < R.shape.width a := by unfold Layout.width; omega
  have hw : x < R.shape.width a := by omega
  have he : x % R.shape.k = i := by
    rcases hx with rfl | rfl
    · exact Nat.mod_eq_of_lt hi'
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hi']
  rcases hz with h | h
  · exact mem_image.mpr ⟨2 * x, (pair_zero_even hw).mpr h, by simpa using he⟩
  · have h' : 2 * x + 1 ∈ R.pairZeros a t := by
      rw [pair_zero_odd hw, Nat.mod_eq_of_lt hn]
      exact h
    refine mem_image.mpr ⟨2 * x + 1, h', ?_⟩
    rw [show (2 * x + 1) / 2 = x by omega, he]

theorem zero_column (hi : i < R.shape.k - 1)
    (hz : (2 * R.shape.m, i) ∉ R.bits 0 ∨ (2 * R.shape.m, R.shape.k + i) ∉ R.bits 0) :
    i ∈ R.tailColumns 0 := by
  have h : i < R.shape.k := by omega
  simp only [tailColumns, if_true]
  rcases hz with h₁ | h₂
  · refine mem_image.mpr ⟨i, ?_, Nat.mod_eq_of_lt h⟩
    rw [missingLow, mem_sdiff, mem_range, mem_rowSet, Layout.width]
    exact ⟨by omega, h₁⟩
  · refine mem_image.mpr ⟨R.shape.k + i, ?_, by rw [Nat.add_mod_left, Nat.mod_eq_of_lt h]⟩
    rw [missingLow, mem_sdiff, mem_range, mem_rowSet, Layout.width]
    exact ⟨by omega, h₂⟩

theorem three_column (hi : i < R.shape.k - 1) (hx : (2 * R.shape.m, i) ∉ R.bits 3)
    (hz : (2 * R.shape.m, R.shape.k + i) ∉ R.bits 3 ∨
      (2 * R.shape.m, R.shape.k + i + 1) ∉ R.bits 3) :
    i ∈ R.tailColumns 3 := by
  have hn := top_width R
  have hi' : i < R.shape.k := by omega
  have hw : i < R.shape.width 3 := by omega
  change i ∈ R.topZeros.image R.topColumn
  rcases hz with h | h
  · refine mem_image.mpr ⟨i, ?_, by simp [topColumn, hi']⟩
    rw [mem_topZeros, Nat.mod_eq_of_lt (show i + R.shape.k < R.shape.width 3 by omega),
      Nat.add_comm i R.shape.k]
    exact ⟨hw, hx, h⟩
  · have he : R.shape.k + i + 1 + R.shape.k = i + R.shape.width 3 := by omega
    refine mem_image.mpr ⟨R.shape.k + i + 1, ?_, ?_⟩
    · rw [mem_topZeros, he, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
      exact ⟨by omega, h, hx⟩
    · unfold topColumn
      split <;> omega

theorem marks_subset (R : Rep) (a : ℕ) :
    R.marks a ⊆ ((range R.shape.m).biUnion (R.pairColumns a)) ∪ R.tailColumns a := by
  intro i h
  obtain ⟨hi, h⟩ := mem_filter.mp h
  have hi' := mem_range.mp hi
  rw [mem_union]
  rcases h with ⟨t, ht, x, hx, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, hx, h⟩
  · exact Or.inl (mem_biUnion.mpr ⟨t, ht, pair_column hi' hx h⟩)
  · exact Or.inr (zero_column hi' h)
  · right
    change i ∈ range R.shape.k \ R.rowSet 2 (2 * R.shape.m)
    rw [mem_sdiff, mem_range, mem_rowSet]
    exact ⟨by omega, h⟩
  · exact Or.inr (three_column hi' hx h)

theorem pairColumns_bound (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (ht : t < R.shape.m) :
    (R.pairColumns a t).card ≤ 2 * R.pairLoss a t := by
  have hb : (R.pairBits a t).card ≤ R.shape.width a := pair_capacity hk hc he ht
  exact card_image_le.trans_eq ((pair_defect hk hc he ht _).mp (Nat.add_sub_of_le hb))

theorem tailColumns_bound (ha : a < 4) (hc : R.bits a ⊆ R.shape.cells a) (he : R.edges a) :
    (R.tailColumns a).card ≤ 2 * R.tailLoss a + if a = 3 then 1 else 0 := by
  have hb : (R.tailBits a).card + R.tailLoss a = R.tailCap a :=
    Nat.add_sub_of_le (tail_capacity ha hc he)
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact card_image_le.trans ((zero_defect hc he).2 _ hb).2.2
  · exact Nat.zero_le _
  · have h' := tail_two_defect hc
    change (R.tailBits 2).card + R.tailLoss 2 = R.shape.k at hb
    change (range R.shape.k \ R.rowSet 2 (2 * R.shape.m)).card ≤ 2 * R.tailLoss 2
    omega
  · exact card_image_le.trans_eq ((top_defect hc he _).mp hb)

/-- At most two marks per unit of loss and one extra on an unpaired odd top. -/
theorem marks_bound (ha : a < 4) (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (hd : R.deficits d a) :
    (R.marks a).card ≤ 2 * d + if a = 3 then 1 else 0 := by
  have h := (loss_iff ha hk hc he d).mp hd.1
  have hp : ((range R.shape.m).biUnion (R.pairColumns a)).card ≤
      2 * ∑ i ∈ range R.shape.m, R.pairLoss a i := by
    rw [mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun _ hi ↦
      pairColumns_bound hk hc he (mem_range.mp hi))
  have ht := tailColumns_bound ha hc he
  exact (card_le_card (marks_subset R a)).trans ((card_union_le _ _).trans
    ((Nat.add_le_add hp ht).trans (by omega)))

/-- The projection of the full rows covers every pair which is not X. -/
theorem numX_le_count (R : Rep) :
    R.shape.numX ≤ ((range R.shape.m).filter R.shape.isX).card := by
  have hs : ((range R.shape.m).filter fun t ↦ ¬R.shape.isX t) ⊆
      R.shape.full.image (fun j ↦ j / 2) := by
    intro t ht
    have hn := (mem_filter.mp ht).2
    by_cases h : 2 * t ∈ R.shape.full
    · exact mem_image.mpr ⟨2 * t, h, by omega⟩
    · have h' : 2 * t + 1 ∈ R.shape.full := by
        by_contra h'
        exact hn ⟨h, h'⟩
      exact mem_image.mpr ⟨2 * t + 1, h', by omega⟩
  have h := (card_le_card hs).trans card_image_le
  have h' := card_filter_add_card_filter_not (s := range R.shape.m) R.shape.isX
  rw [card_range] at h'
  unfold Layout.numX
  omega

theorem numX_bound (ha : a < 4) (hk : 1 ≤ R.shape.k) (hc : R.bits a ⊆ R.shape.cells a)
    (he : R.edges a) (hd : R.deficits d a) : R.shape.numX ≤ d := by
  let S := (range R.shape.m).filter R.shape.isX
  have ht : ∀ i ∈ S, 1 ≤ R.pairLoss a i := by
    intro i hi
    obtain ⟨hi, hX⟩ := mem_filter.mp hi
    have hb : (R.pairBits a i).card < R.shape.width a := hd.2 i hi hX
    unfold pairLoss
    omega
  have hx : S.card ≤ ∑ i ∈ S, R.pairLoss a i := by
    simpa using sum_le_sum ht
  have hl := (loss_iff ha hk hc he d).mp hd.1
  exact (numX_le_count R).trans (hx.trans
    ((sum_le_sum_of_subset (filter_subset _ _)).trans (by omega)))

end P66.Rep
