import Solution
open P66

example : CycleCountStatement generate coefficient := solution
example : ∀ d n : ℕ, 3 ≤ n → exactValue (generate d) n = count n d :=
  fun d ↦ (complete d).matchesGraph
example : ∀ d n : ℕ, 4*d+4 ≤ n →
    (tailPoly (generate d) (n%4)).eval (n : ℚ) = (count n d : ℚ) := P66.main
example : ∀ d a j : ℕ, a < 4 → 4*d+2 < j → coefficient d a j = 0 :=
  fun d a _ ha hj ↦ tableCoeff_zero (bounds d a ha) hj
#print P66.CycleCountStatement
#print P66.Claim
#print P66.vertices
#print P66.independent
#print P66.edges
#print P66.delta
#print P66.family
#print P66.count
#print P66.coefficient
#print axioms P66.solution
#print axioms P66.complete
#print axioms P66.main
#print axioms P66.independence_number
#print axioms P66.degree_generated
#print axioms P66.early
#print axioms P66.exception_list
#print axioms P66.tableCoeff_eq
