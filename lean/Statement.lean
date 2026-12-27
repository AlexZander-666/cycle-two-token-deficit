import Contract

/-! Original parameter domain and output contract. The data generator must be supplied
as concrete definitions in the implementation. There is no existential correctness oracle. -/

namespace P66

def CycleCountStatement (build : ℕ → Tables) (coeffs : ℕ → ℕ → ℕ → ℚ) : Prop :=
  (∀ n : ℕ, 3 ≤ n →
    (∃ S ⊆ vertices n, independent n S ∧ S.card = n * (n / 2) / 2) ∧
    (∀ T ⊆ vertices n, independent n T → T.card ≤ n * (n / 2) / 2)) ∧
  ∀ d : ℕ,
    (∀ n : ℕ, 3 ≤ n → exactValue (build d) n =
      (((Finset.range n).powersetCard 2).powerset.filter (fun s ↦
        independent n s ∧ s.card + d = n * (n / 2) / 2)).card) ∧
    (∀ a : ℕ, a < 4 →
      (tailPoly (build d) a).natDegree ≤ 4*d+2 ∧
      ∀ j : ℕ, coeffs d a j = (tailPoly (build d) a).coeff j) ∧
    (∀ n : ℕ, 4*d+4 ≤ n → (tailPoly (build d) (n%4)).eval (n : ℚ) = (count n d : ℚ)) ∧
    (∀ n v : ℕ, (n,v) ∈ prefixValues (build d) d ↔
      3 ≤ n ∧ n < 4*d+4 ∧ v = count n d) ∧
    (∀ n v : ℕ, (n,v) ∈ exceptions (build d) d ↔ 3 ≤ n ∧ v = count n d ∧
      (v : ℚ) ≠ (tailPoly (build d) (n%4)).eval (n : ℚ))

end P66
