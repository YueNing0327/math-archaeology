/-
SPDX-License-Identifier: Apache-2.0
Inspect the proof terms of the selected result modules.
-/
import Dense
import Endpoint
import Lean

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := ["Conjectures.Millennium.ExponentialChebyshevRigidity","Eighth","Moments","Cube","Generic","Readings","Dense","Single","Witness","Endpoint"]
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
      ("MomentBridge.chebyshev", "Conjectures.Millennium.ExponentialChebyshevRigidity"),
      ("MomentBridge.signed_sum", "MomentBridge.extend_power"),
      ("MomentBridge.rigid", "MomentBridge.chebyshev"),
      ("MomentBridge.rigid", "MomentBridge.signed_sum"),
      ("MomentBridge.rigid", "MomentBridge.recover_zero"),
      ("MomentBridge.support_rigid", "MomentBridge.rigid"),
      ("MomentBridge.finite_coincidences", "MomentBridge.rigid"),
      ("MomentBridge.countable_bad", "MomentBridge.finite_coincidences"),
      ("MomentBridge.outside", "MomentBridge.countable_bad"),
      ("MomentBridge.single_integer_order", "MomentBridge.generic_histogram"),
      ("MomentBridge.rational_witness", "MomentBridge.equal_length"),
      ("MomentBridge.rational_witness", "MomentBridge.equal_power"),
      ("MomentBridge.rational_witness", "MomentBridge.equal_total"),
      ("MomentBridge.rational_witness", "MomentBridge.unequal"),
      ("MomentBridge.rational_bad", "MomentBridge.single_integer_order"),
      ("MomentBridge.rational_bad", "MomentBridge.rational_witness"),
      ("MomentBridge.inside", "MomentBridge.rational_bad"),
      ("MomentBridge.measured_rigid", "MomentBridge.rigid"),
      ("MomentBridge.add_one", "MomentBridge.measured_rigid"),
      ("MomentBridge.add_one", "MomentBridge.same_total"),
      ("MomentBridge.finite_eighth", "MomentBridge.support_rigid"),
      ("MomentBridge.finite_eighth", "ProjectionEighth.cube_bound"),
      ("MomentBridge.sparse_eighth", "MomentBridge.add_one"),
      ("MomentBridge.sparse_eighth", "ProjectionEighth.cube_bound"),
      ("MomentBridge.integer_histogram", "MomentBridge.single_integer_order"),
      ("MomentBridge.integer_eighth", "MomentBridge.integer_histogram"),
      ("MomentBridge.integer_eighth", "ProjectionEighth.cube_bound"),
      ("MomentBridge.uniform_order", "MomentBridge.countable_bad"),
      ("MomentBridge.uniform_order", "MomentBridge.integer_eighth"),
      ("MomentBridge.natural_seed", "ProjectionEighth.example_hits"),
      ("MomentBridge.natural_seed", "ProjectionEighth.example_faces"),
      ("MomentBridge.natural_seed", "ProjectionEighth.example_cells"),
      ("MomentBridge.natural_seed", "ProjectionEighth.extend_faces"),
      ("MomentBridge.natural_seed", "ProjectionEighth.extend_cells"),
      ("MomentBridge.attains", "MomentBridge.natural_seed"),
      ("MomentBridge.exact_generic", "MomentBridge.attains"),
      ("MomentBridge.exact_generic", "MomentBridge.integer_eighth"),
      ("MomentBridge.exact_infinite", "MomentBridge.attains"),
      ("MomentBridge.exact_infinite", "MomentBridge.finite_eighth")] do
    let some (.thmInfo th) := env.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
