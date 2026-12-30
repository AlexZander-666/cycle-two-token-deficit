import PaperMarks
import PaperInverse
import P66Controls
import Lean

open Lean Elab Command
set_option pp.fullNames true
set_option pp.universes true
run_cmd do
  let env ← getEnv
  let modules := #[`P66Bound,`P66Maximum,`P66Controls]
  let mut names : Array Name := #[`P66.solution]
  for (n,_) in env.constants do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx.toNat]! then
        names := names.push n
  for n in names.qsort (fun x y => x.toString < y.toString) do
    let ci ← getConstInfo n
    let ax ← collectAxioms n
    for x in ax do
      unless [`propext,`Classical.choice,`Quot.sound].contains x do
        throwError "unexpected axiom {x} in {n}"
    let t ← liftTermElabM do Meta.ppExpr ci.type
    IO.println (Json.compress (Json.mkObj [("decl",toJson n.toString),
      ("type",toJson (toString t)),("axioms",toJson (ax.map Name.toString))]))
