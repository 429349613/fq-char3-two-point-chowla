import Issue2Selection
open Lean Elab Command
set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames
  let requested := #[`ClosedOnto,`ClosedPrim,`SyzygyBasis,`SyzygyKernel,`SyzygyPairs,`SyzygyMoment,`SyzygyNormalization,`ClosedPrinted,`ClosedWindow,`ClosedScale,`Closed32,`ClosedGood,`ClosedBox,`ClosedBad,`ClosedRare,`ClosedAverage,`ClosedCauchy,`ClosedCenters,`ClosedSelected,`ClosedLevel,`ClosedSchedule,`ClosedAsymptotic,`Issue2Selection]
  let all := mods.filter (fun m => requested.contains m)
  unless all.size == requested.size do throwError "Missing supplementary imports"
  for m in all do liftIO <| IO.println s!"MODULE {m}"
  let items := env.constants.fold (init := (#[] : Array (Name × Name))) fun acc n info =>
    match env.getModuleIdxFor? n with
    | some k =>
      let m := mods[k]?.getD .anonymous
      if requested.contains m then
        match info with
        | .thmInfo _ | .axiomInfo _ => acc.push (m,n)
        | _ => acc
      else acc
    | none => acc
  for m in all do
    unless mods.contains m do throwError "Missing module {m}"
  for (m,n) in items.qsort (fun a b => a.2.toString < b.2.toString) do
    let deps ← Lean.collectAxioms n
    for a in deps do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {n} ({m})"
    liftIO <| IO.println s!"OK {m} {n} {deps}"
  liftIO <| IO.println s!"CHECKED {items.size} declarations, 0 nonstandard axioms"

#print axioms PaperThree.Lattice.fixed_product_selection
