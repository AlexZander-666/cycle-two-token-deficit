import Main
import Statement
import Attainment
import Coeff

namespace P66

/-- The j-th coefficient in ascending order, for residue a. -/
def coefficient (d a j : ℕ) : ℚ :=
  tableCoeff a (generate d a) Prod.fst Prod.snd j

def Claim : Prop := CycleCountStatement generate coefficient

theorem solution : Claim := by
  refine ⟨independence_number, fun d ↦ ⟨(complete d).matchesGraph, ?_, main d, early d,
    exception_list d⟩⟩
  exact fun a ha ↦ ⟨degree_generated d ha, fun j ↦ tableCoeff_eq _ _ _ _ _⟩

end P66

#print axioms P66.solution
