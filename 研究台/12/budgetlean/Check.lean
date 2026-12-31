/-
SPDX-License-Identifier: Apache-2.0
Audit public types, axiom sets and direct proof dependencies; no numerical tests.
-/
import BudgetModels
import Lean

#check @SignedBudget.column_budget
#check @SignedBudget.entropy_budget
#check @SignedBudget.entropy_necessary
#check @SignedBudget.list_budget
#print axioms Conjectures.InfoInequalities.Submodular
#print axioms Conjectures.CenterManuscripts.ComponentClassification
#print axioms SignedBudget.decreasing
#print axioms SignedBudget.telescope
#print axioms SignedBudget.column_budget
#print axioms SignedBudget.entropy_monotone
#print axioms SignedBudget.entropy_budget
#print axioms SignedBudget.entropy_necessary
#print axioms SignedBudget.list_budget

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let info := "Conjectures.InfoInequalities.Submodular"
  let center := "Conjectures.CenterManuscripts.ComponentClassification"
  let modules := [info, center, "MonotoneBudget", "BudgetModels"]
  let mut items := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if modules.contains mod then items := items.push (n, mod)
  for (n, mod) in items.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    for x in axs do
      unless ["Classical.choice","propext","Quot.sound"].contains x.toString do
        throwError "non-standard dependency of {n}: {x}"
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{items.size}"
  let ns := "SignedBudget."
  for (a,b) in [
      ("telescope",ns ++ "split"),
      ("telescope",ns ++ "decreasing"),
      ("column_budget",ns ++ "telescope"),
      ("column_budget",ns ++ "decreasing"),
      ("mass_antitone","EntropyFiber.mem"),
      ("entropy_monotone","EntropyFiber.positive"),
      ("entropy_monotone",ns ++ "mass_antitone"),
      ("entropy_budget",info),
      ("entropy_budget",ns ++ "entropy_monotone"),
      ("entropy_budget",ns ++ "column_budget"),
      ("entropy_necessary",ns ++ "entropy_budget"),
      ("list_formula",center),
      ("list_budget",ns ++ "list_formula"),
      ("list_budget",ns ++ "column_budget")] do
    let caller := (ns ++ a).toName
    let callee := b.toName
    let some (.thmInfo th) := env.find? caller | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
