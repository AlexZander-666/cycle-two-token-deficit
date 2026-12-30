import Actual
import Remainder

/-!
# The independence number of the labelled two-token graph

Choose each full lower side, all lower positions in the final diameter pair,
and the first band when the top row is isolated. The proof returns to the original
symmetric-difference definition for both attainment and the universal upper bound.
-/

namespace P66

open Finset

variable {n j x : ℕ}

def lastBand (n : ℕ) : ℕ := if n % 4 = 0 then n else if n % 4 = 1 then 0 else n / 2

/-- In zero-based row coordinates all selected rows have even indices. -/
def lowWitness (n : ℕ) : Finset (ℕ × ℕ) :=
  let m := (actualLayout n).m
  ((range m).image (fun i ↦ 2 * i) ×ˢ range n) ∪ ({2 * m} ×ˢ range (lastBand n))

theorem mem_lowWitness :
    (j, x) ∈ lowWitness n ↔
      ((∃ i < (actualLayout n).m, 2 * i = j) ∧ x < n) ∨
        (j = 2 * (actualLayout n).m ∧ x < lastBand n) := by
  simp only [lowWitness, mem_union, mem_product, mem_image, mem_range, mem_singleton]

theorem lowWitness_even (h : (j, x) ∈ lowWitness n) : j % 2 = 0 := by
  rcases mem_lowWitness.mp h with ⟨⟨i, _, rfl⟩, _⟩ | ⟨rfl, _⟩ <;> omega

theorem lowWitness_subset (hn : 3 ≤ n) :
    lowWitness n ⊆ (actualLayout n).cells (n % 4) := by
  rintro ⟨j, x⟩ h
  rw [actual_cell hn]
  rw [mem_lowWitness] at h
  simp only [actualLayout, lastBand] at h
  rcases h with ⟨⟨i, hi, rfl⟩, hx⟩ | ⟨rfl, hx⟩ <;> split_ifs at * <;> omega

theorem lowWitness_card (hn : 3 ≤ n) : (lowWitness n).card = alpha n := by
  have hi : Function.Injective (fun i : ℕ ↦ 2 * i) := by intro i j eq; dsimp at eq; omega
  rw [← actual_capacity hn, Layout.capacity, actual_width]
  unfold lowWitness
  dsimp only
  rw [card_union_of_disjoint, card_product, card_product, card_image_of_injective _ hi,
    card_range, card_range, card_range, card_singleton, one_mul]
  · rfl
  · rw [disjoint_left]
    rintro ⟨j, x⟩ h₁ h₂
    obtain ⟨i, hi, he⟩ := mem_image.mp (mem_product.mp h₁).1
    have hj := mem_singleton.mp (mem_product.mp h₂).1
    rw [mem_range] at hi
    dsimp only at he hj
    omega

theorem lowWitness_odd_top (hn : 3 ≤ n) (ho : n % 4 % 2 = 1)
    (h : ((n - 1) / 2 - 1, x) ∈ lowWitness n) : x < n / 2 := by
  rw [mem_lowWitness] at h
  simp only [actualLayout, lastBand] at h
  rcases h with ⟨⟨i, hi, he⟩, hx⟩ | ⟨he, hx⟩ <;> split_ifs at * <;> omega

theorem lowWitness_edges (hn : 3 ≤ n) :
    (Rep.mk (actualLayout n) (lowWitness n)).edges (n % 4) := by
  unfold Rep.edges
  dsimp only
  rw [actual_bits, actual_width, actual_longRows hn]
  refine ⟨?_, ?_, ?_⟩
  · intro j _ x _ hx
    have h := lowWitness_even hx
    have hy (y : ℕ) : (j, y) ∉ lowWitness n := by
      intro hm
      have := lowWitness_even hm
      omega
    exact ⟨hy _, hy _⟩
  · intro h i _ hi
    have h₁ := lowWitness_even hi
    have hy (y : ℕ) : ((n - 1) / 2 - 1, y) ∉ lowWitness n := by
      intro hm
      have := lowWitness_even hm
      omega
    exact ⟨hy _, hy _, hy _, hy _⟩
  · intro ho x _ hx hy
    have h₁ := lowWitness_odd_top hn ho hx
    have h₂ := lowWitness_odd_top hn ho hy
    change (x + n / 2) % n < n / 2 at h₂
    rw [Nat.mod_eq_of_lt (by omega)] at h₂
    omega

/-- The chosen labelled family reaches the proposed maximum. -/
theorem alpha_attained (hn : 3 ≤ n) :
    ∃ S ⊆ vertices n, independent n S ∧ S.card = alpha n := by
  obtain ⟨s, hs⟩ := packed_exists hn (lowWitness_subset hn)
  refine ⟨arcSelection s, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_arcSelection.mp hx
    exact a.mem
  · rw [independent_arcSelection hn, ← actual_edges hn, hs]
    exact lowWitness_edges hn
  · rw [arcSelection_card, ← packed_card, hs, lowWitness_card hn]

/-- Every independent selection in the original graph obeys the same upper bound. -/
theorem independent_le_alpha (hn : 3 ≤ n) {T : Finset (Finset ℕ)}
    (hT : T ⊆ vertices n) (hi : independent n T) : T.card ≤ alpha n := by
  obtain ⟨s, rfl⟩ := arcSelection_exists hT
  have he := (actual_edges hn s).mpr ((independent_arcSelection hn s).mp hi)
  have hc : (Rep.mk (actualLayout n) (packed s)).bits (n % 4) ⊆
      (actualLayout n).cells (n % 4) := by
    rw [actual_bits]
    exact packed_subset hn s
  have hk : 1 ≤ (actualLayout n).k := by simp only [actualLayout]; omega
  have h := Rep.bits_capacity (Nat.mod_lt n (by decide : 0 < 4)) hk hc he
  rw [actual_bits, packed_card] at h
  rw [arcSelection_card, ← actual_capacity hn]
  exact h

theorem independence_number (n : ℕ) (hn : 3 ≤ n) :
    (∃ S ⊆ vertices n, independent n S ∧ S.card = alpha n) ∧
    (∀ T ⊆ vertices n, independent n T → T.card ≤ alpha n) :=
  ⟨alpha_attained hn, fun _ hT hi ↦ independent_le_alpha hn hT hi⟩

end P66
