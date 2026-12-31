/- SPDX-License-Identifier: Apache-2.0
   Theorem body and axiom audit, not a source-text search. -/
import Uniform
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let names := ["Prefix","Four","Uniform"]
  let mut entries := #[]
  for (n, _) in e.constants.toList do
    let some idx := e.getModuleIdxFor? n | continue
    let mod := e.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n, mod)
  for (n, mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  for (caller, callee) in [
      ("FourExtra.sync", "WordProbe.along"),
      ("FourExtra.sync", "WordProbe.together"),
      ("FourExtra.triangular", "FourExtra.sync"),
      ("FourExtra.triangular", "WordProbe.AtMost.cross"),
      ("FourExtra.skew_split", "WordProbe.AtMost.minor"),
      ("FourExtra.skew_split", "WordProbe.Affine.skew"),
      ("FourExtra.peel", "FourExtra.sync"),
      ("FourExtra.thin_performance", "FourExtra.triangular"),
      ("FourExtra.thin_performance", "FourExtra.peel"),
      ("FourExtra.thin_performance", "FourExtra.skew_split"),
      ("FourExtra.thin_performance", "WordProbe.AtMost.cross"),
      ("FourExtra.short", "FourExtra.thin_performance"),
      ("FourExtra.short", "WordProbe.costs"),
      ("FourExtra.short", "WordProbe.Hidden.profile_bound"),
      ("FourExtra.short", "WordProbe.Hidden.detect"),
      ("FourExtra.uniform", "FourExtra.short"),
      ("FourExtra.uniform", "GridProbe.replace_blocks"),
      ("FourExtra.uniform", "GridProbe.affine"),
      ("FourExtra.uniform", "GridProbe.LinearSlots.pure")] do
    let some (.thmInfo th) := e.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
