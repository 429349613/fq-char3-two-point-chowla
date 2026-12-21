import NapNewTheorems

/-!
# `#print axioms` dump for every public declaration of `NapNewTheorems` (Author: nap)

Run with `lake env lean AxiomsDump.lean` from the project root (the audit script
`../scripts/audit_axioms_and_grep.py` does this and writes `../AXIOMS_LOG.txt`).

The command `#nap_print_axioms_all` enumerates every non-internal theorem and definition whose
module name starts with `NapNewTheorems`, runs the genuine `#print axioms` command on each of
them (sorted by name), prints a summary line, and raises an error (non-zero exit code) if any
declaration depends on anything other than the three standard foundations of Lean 4 + Mathlib,
`propext`, `Classical.choice` and `Quot.sound`.
-/

open Lean Elab Command

/-- Print `#print axioms` for every public declaration of the `NapNewTheorems` library. -/
elab "#nap_print_axioms_all" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let modNames := env.header.moduleNames
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := modNames[idx.toNat]!
    unless (`NapNewTheorems).isPrefixOf modName do continue
    if n.isInternal || n.isInternalDetail then continue
    if isAuxRecursor env n || isNoConfusion env n then continue
    match ci with
    | .thmInfo _ | .defnInfo _ => names := names.push n
    | _ => pure ()
  let sorted := names.qsort fun a b => a.toString < b.toString
  let mut bad : Array (Name × Array Name) := #[]
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  for n in sorted do
    elabCommand (← `(command| #print axioms $(mkIdent n)))
    match env.find? n with
    | some (.thmInfo _) => nThm := nThm + 1
    | _ => nDef := nDef + 1
    let axs ← liftCoreM (collectAxioms n)
    let extra := axs.filter fun a => !allowed.contains a
    unless extra.isEmpty do bad := bad.push (n, extra)
  logInfo m!"NapNewTheorems axiom audit: {sorted.size} public declarations \
    ({nThm} theorems, {nDef} definitions); non-standard-axiom offenders: {bad.size}"
  unless bad.isEmpty do
    throwError "non-standard axioms detected: {bad}"

#nap_print_axioms_all
