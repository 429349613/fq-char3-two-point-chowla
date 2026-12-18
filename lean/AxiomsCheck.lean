module

import Lean
import OddTwin.AllFiniteFields

open Lean Elab Command

/-!
Transitive kernel axiom audit across every public theorem and axiom in
`OddTwin.*`, `CslibFrontier.*`, and `HayesCharacters.*` imported by
`OddTwin.AllFiniteFields`.
-/

run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let names := env.constants.fold (fun acc name info =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let mod := moduleNames[idx]?.getD .anonymous
      if (`OddTwin).isPrefixOf mod || (`CslibFrontier).isPrefixOf mod || (`HayesCharacters).isPrefixOf mod then
        match info with
        | .thmInfo _ | .axiomInfo _ => if isPrivateName name then acc else acc.push name
        | _ => acc
      else acc
    | none => acc) (#[] : Array Name)
  let mut checked := 0
  for name in names.qsort (fun a b => a.toString < b.toString) do
    let deps ← Lean.collectAxioms name
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Disallowed axiom {ax} in {name}"
    checked := checked + 1
  let mut modCount := 0
  for m in moduleNames do
    if (`OddTwin).isPrefixOf m || (`CslibFrontier).isPrefixOf m || (`HayesCharacters).isPrefixOf m then
      modCount := modCount + 1
  liftIO <| IO.println s!"TRANSITIVE_MODULES_AUDITED={modCount}"
  liftIO <| IO.println s!"TRANSITIVE_THEOREMS_AUDITED={checked}"
  liftIO <| IO.println "NON_STANDARD_AXIOMS=0"
