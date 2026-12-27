import Representative
import Composition
import Contract
import Mathlib.Data.Finset.Sigma

namespace P66
open Finset

abbrev Code66 := Σ _ : Rep, List ℕ × List ℕ

/-- Exact finite objects on the right side of (1), with the optional initial run grouped. -/
def codes (n d : ℕ) : Finset Code66 :=
  (representatives d (n % 4)).sigma fun R ↦ (R.key (n%4)).lengthPairs (n%4) (n/4)

theorem mem_codes {n d : ℕ} {R : Rep} {v w : List ℕ} :
    (⟨R,v,w⟩ : Code66) ∈ codes n d ↔ R ∈ representatives d (n%4) ∧
      (v,w) ∈ (R.key (n%4)).lengthPairs (n%4) (n/4) := by
  rw [codes, Finset.mem_sigma]

theorem card_codes (n d : ℕ) : (codes n d).card = exactValue (generate d) n := by
  rw [codes, card_sigma, exactValue, tableCount_generate]
  exact sum_congr rfl fun R _ ↦ Term.card_lengthPairs _ _ _

theorem degree_generated (d : ℕ) {a : ℕ} (ha : a < 4) :
    (tailPoly (generate d) a).natDegree ≤ 4*d+2 :=
  degree_tablePoly (bounds d a ha)

theorem tail_codes {n d : ℕ} (hn : 4*d+4 ≤ n) :
    predicted (generate d) n = ((codes n d).card : ℚ) := by
  rw [card_codes, predicted_eq]
  exact eval_tablePoly_tail (bounds d (n%4) (by omega)) hn

theorem goal_iff :
    Goal generate ↔ ∀ d n, 3 ≤ n → (codes n d).card = (family n d).card := by
  constructor
  · intro h d n hn
    rw [card_codes]
    exact (h d).matchesGraph n hn
  · intro h d
    refine ⟨bounds d, ?_⟩
    intro n hn
    rw [← card_codes]
    exact h d n hn

end P66
