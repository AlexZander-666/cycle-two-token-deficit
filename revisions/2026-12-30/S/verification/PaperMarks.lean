import PaperMarks
import Lean

open Lean Elab Command
set_option pp.fullNames true
set_option pp.universes true

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      if env.header.moduleNames[i.toNat]! == `PaperMarks then
        names := names.push n
  unless names.contains `P66.PaperMarks.equation_one && names.contains `P66.PaperMarks.countAt_contract do
    throwError "missing multiplicity declarations"
  for n in names.qsort (fun x y => x.toString < y.toString) do
    let ci ← getConstInfo n
    let ax ← Lean.collectAxioms n
    for x in ax do
      unless [`propext, `Classical.choice, `Quot.sound].contains x do
        throwError "unexpected axiom {x} in {n}"
    let t ← liftTermElabM do Meta.ppExpr ci.type
    IO.println (Json.compress (Json.mkObj [("decl",toJson n.toString),
      ("type",toJson (toString t)),("axioms",toJson (ax.map Name.toString))]))
