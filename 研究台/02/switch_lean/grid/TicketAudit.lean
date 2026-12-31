/- SPDX-License-Identifier: Apache-2.0
   Theorem body and axiom audit, not a source-text search. -/
import Protocol
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let names := ["DiscreteDegree","Tickets","Blocks","Protocol"]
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
      ("GridProbe.Deg.scale", "GridProbe.Deg.refine"),
      ("GridProbe.on_simplex", "GridProbe.Deg.scale"),
      ("GridProbe.segment_deg", "GridProbe.Deg.linear"),
      ("GridProbe.segment_deg", "GridProbe.Deg.sum"),
      ("GridProbe.replace", "GridProbe.on_simplex"),
      ("GridProbe.replace", "GridProbe.segment_deg"),
      ("GridProbe.replace", "GridProbe.encoded_surjective"),
      ("GridProbe.replace", "GridProbe.encoded_ticket"),
      ("GridProbe.replace_blocks", "GridProbe.replace"),
      ("GridProbe.all_tickets", "GridProbe.replace_blocks"),
      ("GridProbe.all_tickets", "GridProbe.affine"),
      ("GridProbe.all_tickets", "GridProbe.decompose"),
      ("GridProbe.all_tickets", "GridProbe.LinearSlots.pure"),
      ("GridProbe.all_tickets", "GridProbe.expand_map"),
      ("GridProbe.all_tickets", "WordProbe.Hidden.all_words")] do
    let some (.thmInfo th) := e.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
