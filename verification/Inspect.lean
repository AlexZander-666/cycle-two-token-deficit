import Solution
import Lean
open Lean Elab Command
set_option pp.fullNames true
set_option pp.universes true
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if ["Actual", "Arc", "Attainment", "Classify", "Coeff", "Composition", "Contract", "Gap", "HSum", "Horizontal", "HorizontalCore", "HorizontalInverse", "Join", "LayoutRun", "Main", "Marks", "Original", "Pair", "Partition", "Remainder", "Representative", "RingWord", "RunCount", "Runs", "Solution", "Statement", "Stretch", "Tail", "VFiber", "Vertical", "WidthSum"].contains m.toString then
        names := names.push n
  for n in names.qsort (fun x y ↦ x.toString < y.toString) do
    let ci ← getConstInfo n
    let ax ← Lean.collectAxioms n
    let t ← liftTermElabM do Meta.ppExpr ci.type
    IO.println (Json.compress (Json.mkObj [("decl",toJson n.toString),("type",toJson (toString t)),("axioms",toJson (ax.map Name.toString))]))
