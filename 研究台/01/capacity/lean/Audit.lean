/-
SPDX-License-Identifier: Apache-2.0
Audit the compiled proof terms (not source-text matches).
-/
import FiveCycle
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let names := ["Conjectures.SampleCompression.ClassSizeCapacityBound",
    "Conjectures.ZeroErrorCodes.FractionalCliqueCoverCertificate", "FractionalCapacity", "FiveCycle"]
  let mut entries := #[]
  for (n, _) in e.constants.toList do
    let some idx := e.getModuleIdxFor? n | continue
    let mod := e.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n, mod)
  for (n, mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  let ns := "FractionalCapacity."
  let ex := ns ++ "FiveCycle."
  for (caller, callee) in [
      (ns ++ "wins_le", "Conjectures.ZeroErrorCodes.FractionalCliqueCoverCertificate"),
      (ns ++ "class_bound", "Conjectures.SampleCompression.ClassSizeCapacityBound"),
      (ns ++ "class_bound", ns ++ "wins_le"),
      (ns ++ "menu_bound", ns ++ "wins_le"),
      (ex ++ "at_most_two", ns ++ "wins_le"),
      (ex ++ "at_least_three", ns ++ "class_bound"),
      (ex ++ "side_lower", ns ++ "menu_bound"),
      (ex ++ "sharp", ex ++ "side_lower"),
      (ex ++ "sharp", ex ++ "side_upper")] do
    let some (.thmInfo th) := e.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
