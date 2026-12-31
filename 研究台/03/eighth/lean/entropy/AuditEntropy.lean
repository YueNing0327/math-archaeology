/-
SPDX-License-Identifier: Apache-2.0
Inspect compiled proof terms for the separate entropy appendix.
-/
import RowWitness
import Lean

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let up := "Conjectures.MolsTen.GibbsRelativeEntropyNonnegative"
  let names := [up,"EntropyGap","RowWitness"]
  let mut entries := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n,mod)
  for (n,mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  let ns := "EntropyGap."
  for (caller,callee) in [
      ("positive_cap",up),
      ("ordered_bounds",ns ++ "positive_cap"), ("ordered_bounds",ns ++ "positive_floor"),
      ("row_bounds",ns ++ "ordered_bounds"), ("remainder_bounds",ns ++ "row_bounds"),
      ("load_gap",ns ++ "remainder_bounds"), ("load_gap",ns ++ "remainder_identity"),
      ("entropy_bound",ns ++ "load_gap"), ("row_witness",ns ++ "load_tie"),
      ("row_witness",ns ++ "load_four_one"), ("row_extremum",ns ++ "row_witness"),
      ("row_extremum",ns ++ "entropy_bound")] do
    let some (.thmInfo th) := env.find? (ns ++ caller).toName
        | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{ns ++ caller}\t{callee}"
