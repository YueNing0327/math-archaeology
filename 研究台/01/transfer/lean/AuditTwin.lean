/-
SPDX-License-Identifier: Apache-2.0
Kernel constant inspection for alternative readouts.
-/
import Frame
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let mut entries := #[]
  for (n,_) in e.constants.toList do
    let some idx := e.getModuleIdxFor? n | continue
    let mod := e.header.moduleNames[idx.toNat]!.toString
    if ["Twin","Frame"].contains mod then entries := entries.push (n,mod)
  for (n,mod) in entries.qsort (fun x y => x.1.toString < y.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  for (x,y) in [("twin_readout","Finset.all_card_le_biUnion_card_iff_existsInjective'"),
      ("twin_floor","DeskTransfer.twin_readout"),
      ("twin_floor","DeskTransfer.fiber_cover"),
      ("frame_code","DeskTransfer.frame_fiber"),
      ("frame_code","DeskTransfer.frame_bound"),
      ("frame_code","DeskTransfer.twin_floor"),
      ("sharp_parallel","DeskTransfer.parallel_code"),
      ("sharp_opposite","DeskTransfer.frame_code"),
      ("sharp_opposite","DeskTransfer.twin_readout")] do
    let caller := "DeskTransfer." ++ x
    let some (.thmInfo th) := e.find? caller.toName | throwError "missing theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains y.toName do throwError "missing {caller} → {y}"
    IO.println s!"USED\t{caller}\t{y}"
