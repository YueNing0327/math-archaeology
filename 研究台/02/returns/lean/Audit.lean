/-
SPDX-License-Identifier: Apache-2.0
Inspect the proof terms of the selected result modules.
-/
import Certificate
import Suite
import Gates
import Sharp
import Lean

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := ["Conjectures.GeneralizedRamanujan.HeckeCompressionDefect","Conjectures.Liuxiv.FilteredWordTrace","Window","Certificate","Sharp","Trace","BlindChain","Needle","Suite","Gates"]
  let mut entries := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n, mod)
  for (n, mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  for (caller, callee) in [
      ("HiddenReturns.split_identity", "Conjectures.GeneralizedRamanujan.HeckeCompressionDefect"),
      ("HiddenReturns.kill_reach", "HiddenReturns.split_identity"),
      ("HiddenReturns.stop", "HiddenReturns.kill_reach"),
      ("HiddenReturns.stop", "HiddenReturns.full_reach"),
      ("HiddenReturns.window_cap", "HiddenReturns.stop"),
      ("HiddenReturns.window_cap", "HiddenReturns.hidden_stall"),
      ("HiddenReturns.window", "HiddenReturns.window_cap"),
      ("HiddenReturns.necessary", "HiddenReturns.kill_reach"),
      ("HiddenReturns.invariant_iff", "HiddenReturns.necessary"),
      ("HiddenReturns.invariant_iff", "HiddenReturns.sufficient"),
      ("HiddenReturns.no_return", "HiddenReturns.pool_le"),
      ("HiddenReturns.criterion", "HiddenReturns.no_return"),
      ("HiddenReturns.criterion", "HiddenReturns.pool_safe"),
      ("HiddenReturns.criterion", "HiddenReturns.sufficient"),
      ("HiddenReturns.canonical", "HiddenReturns.pool_safe"),
      ("HiddenReturns.canonical", "HiddenReturns.pool_le"),
      ("HiddenReturns.Delay.sharp", "HiddenReturns.Delay.dim"),
      ("HiddenReturns.Delay.sharp", "HiddenReturns.Delay.erased"),
      ("HiddenReturns.Delay.sharp", "HiddenReturns.Delay.positive_zero"),
      ("HiddenReturns.Blocks.blind", "HiddenReturns.Blocks.prefix_trace"),
      ("HiddenReturns.Blocks.same_except", "HiddenReturns.Blocks.blind"),
      ("HiddenReturns.Blocks.reverse_probes", "HiddenReturns.Blocks.same_except"),
      ("HiddenReturns.Blocks.reverse_probes", "HiddenReturns.window"),
      ("HiddenReturns.Blocks.reverse_probes", "HiddenReturns.Blocks.as_op"),
      ("HiddenReturns.BlindChain.sharp", "HiddenReturns.Blocks.blind"),
      ("HiddenReturns.BlindChain.sharp", "HiddenReturns.BlindChain.dim"),
      ("HiddenReturns.BlindChain.sharp", "HiddenReturns.BlindChain.first_and_only"),
      ("HiddenReturns.Needle.timed", "HiddenReturns.Needle.walk"),
      ("HiddenReturns.Needle.exact_word", "HiddenReturns.Needle.timed"),
      ("HiddenReturns.Needle.prescribed", "HiddenReturns.Blocks.blind"),
      ("HiddenReturns.Needle.prescribed", "HiddenReturns.Needle.exact_word"),
      ("HiddenReturns.Needle.prescribed", "HiddenReturns.Blocks.as_op"),
      ("HiddenReturns.Suite.complete_iff", "HiddenReturns.Needle.prescribed"),
      ("HiddenReturns.Suite.complete_iff", "HiddenReturns.window"),
      ("HiddenReturns.Suite.optimal", "HiddenReturns.Suite.size"),
      ("HiddenReturns.Suite.optimal", "HiddenReturns.Suite.least_iff"),
      ("HiddenReturns.Suite.least_iff", "HiddenReturns.Suite.complete_iff"),
      ("HiddenReturns.Blocks.prefix_trace", "Conjectures.Liuxiv.FilteredWordTrace"),
      ("HiddenReturns.Gates.matrix_defect", "Conjectures.GeneralizedRamanujan.HeckeCompressionDefect"),
      ("HiddenReturns.Gates.gram", "HiddenReturns.Gates.matrix_defect"),
      ("HiddenReturns.Gates.adjoint_test", "HiddenReturns.Gates.gram"),
      ("HiddenReturns.Gates.adjoint_test", "HiddenReturns.Gates.no_escape"),
      ("HiddenReturns.Gates.recover", "HiddenReturns.Gates.one_contrast"),
      ("HiddenReturns.Gates.recover", "HiddenReturns.Gates.stationary")] do
    let some (.thmInfo th) := env.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
