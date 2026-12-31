/-
SPDX-License-Identifier: Apache-2.0
Audit elaborated declarations and kernel proof-term dependencies.
-/
import Extrema
import Equality
import Lean

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let names := ["Eighth","Cube","Witness","Equality","SecondMoment","Parity","Extrema"]
  let mut entries := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if names.contains mod then entries := entries.push (n,mod)
  for (n,mod) in entries.qsort (fun a b => a.1.toString < b.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
  for (caller,callee) in [
      ("one_sided","pointwise"), ("perm_bound","one_sided"),
      ("histogram_bound","perm_bound"), ("histogram_bound","perm_of_hist"),
      ("histogram_bound","cancel_shift"), ("constant_shift_bound","histogram_bound"),
      ("SameFaces.shift","constant_on_cube"), ("cube_bound","constant_shift_bound"),
      ("cube_bound","SameFaces.shift"), ("constant_shift_bound","orient"),
      ("sharp_all","example_faces"), ("sharp_all","example_hits"),
      ("sharp_all","example_cells"), ("sharp_all","extend_faces"),
      ("sharp_all","extend_cells"), ("sharp_all","extend_hits"),
      ("equality_profile","equality_step"), ("equality_profile","pointwise"),
      ("profile_sum","equal_levels"), ("profile_values","profile_sum"),
      ("equality_iff","equality_profile"), ("equality_iff","profile_values"),
      ("moment_direction","delta_bounds"), ("moment_direction","force_exception"),
      ("moment_bound","energy_difference"), ("moment_bound","moment_direction"),
      ("cube_moment_bound","moment_bound"), ("cube_moment_bound","SameFaces.shift"),
      ("cube_moment_bound","orient"), ("checker_faces","weight_flip"),
      ("cube_moment_sharp","moment_sharp"), ("cube_moment_sharp","checker_faces"),
      ("histogram_extremum","cube_bound"), ("histogram_extremum","sharp_all"),
      ("moment_extremum","cube_moment_bound"), ("moment_extremum","cube_moment_sharp")] do
    let some (.thmInfo th) := env.find? ("ProjectionEighth." ++ caller).toName
        | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains ("ProjectionEighth." ++ callee).toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
