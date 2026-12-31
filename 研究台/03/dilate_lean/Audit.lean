/-
SPDX-License-Identifier: Apache-2.0
Inspect compiled proof terms for the finite moment transfer.
-/
import Supremum
import Lean

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let up := "Conjectures.MolsTen.DeltaEncodingTelescopingIdentity"
  let names := [up,"Dilate","Transfer","Binary","Supremum"]
  let mut entries := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n,mod)
  for (n,mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  let ns := "MomentLift."
  for (caller,callee) in [
      ("telescope",up),
      ("spread_gap",ns ++ "telescope"),
      ("spread_power",ns ++ "spread_gap"),
      ("spread_xlog",ns ++ "spread_gap"),
      ("spread_xlog",ns ++ "xlog_mul"),
      ("spread_mass",ns ++ "telescope"),
      ("transform_power",ns ++ "spread_power"),
      ("transform_xlog",ns ++ "spread_xlog"),
      ("transform_mass",ns ++ "spread_mass"),
      ("kill",ns ++ "transform_power"),
      ("enforce_power",ns ++ "kill"),
      ("enforce_power",ns ++ "transform_power"),
      ("enforce_xlog",ns ++ "transform_xlog"),
      ("rate_step",ns ++ "transform_error"),
      ("rate_step",ns ++ "transform_mass"),
      ("rate_error",ns ++ "rate_step"),
      ("transfer",ns ++ "rate_error"),
      ("transfer",ns ++ "enforce_power"),
      ("transfer",ns ++ "enforce_xlog"),
      ("pad_error",ns ++ "control"),
      ("pad_error",ns ++ "length_bound"),
      ("binary_padding",ns ++ "pad_error"),
      ("binary_padding",ns ++ "pad_gap"),
      ("binary_transfer",ns ++ "enforce_integral"),
      ("binary_transfer",ns ++ "transfer"),
      ("binary_transfer",ns ++ "binary_padding"),
      ("upper_bounds_eq",ns ++ "binary_transfer"),
      ("supremum_iff",ns ++ "upper_bounds_eq")] do
    let some (.thmInfo th) := env.find? (ns ++ caller).toName
        | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{ns ++ caller}\t{callee}"
