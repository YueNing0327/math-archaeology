/-
SPDX-License-Identifier: Apache-2.0
Audit the compiled proof terms (not source-text matches).
-/
import Peak
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let names := ["Stability","Adjoint","Peak"]
  let mut entries := #[]
  for (n, _) in e.constants.toList do
    let some idx := e.getModuleIdxFor? n | continue
    let mod := e.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n, mod)
  for (n, mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  let ns := "DeskStability."
  for (caller, callee) in [
      (ns ++ "estimates", ns ++ "err_step"),
      (ns ++ "estimates", ns ++ "leak_step"),
      (ns ++ "two_leaks", ns ++ "estimates"),
      (ns ++ "equal_leaks", ns ++ "two_leaks"),
      (ns ++ "leak_sq", ns ++ "two_step"),
      (ns ++ "leak_sq_rev", ns ++ "leak_sq"),
      (ns ++ "adjoint", ns ++ "leak_sq"),
      (ns ++ "adjoint", ns ++ "leak_sq_rev"),
      (ns ++ "adjoint", ns ++ "equal_leaks"),
      (ns ++ "adjoint", ns ++ "contractive"),
      (ns ++ "symmetric", ns ++ "adjoint"),
      (ns ++ "peak_tie", ns ++ "change_formula"),
      (ns ++ "adjoint_uniform", ns ++ "adjoint"),
      (ns ++ "adjoint_uniform", ns ++ "worst_length")] do
    let some (.thmInfo th) := e.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
