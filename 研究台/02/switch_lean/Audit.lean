/- SPDX-License-Identifier: Apache-2.0
   Theorem body and axiom audit, not a source-text search. -/
import Final
import Lean

open Lean in
#eval show CoreM Unit from do
  let e ← getEnv
  let names := ["Word","Split","Switch","Profile","Hidden","Memory","Sharp","Extremal","Realize","Final"]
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
      ("WordProbe.glue", "WordProbe.along"),
      ("WordProbe.glue", "WordProbe.together"),
      ("WordProbe.merge_three", "WordProbe.Affine.skew"),
      ("WordProbe.merge_three", "WordProbe.AtMost.minor"),
      ("WordProbe.triple", "WordProbe.merge_three"),
      ("WordProbe.detect", "WordProbe.triple"),
      ("WordProbe.detect", "WordProbe.glue"),
      ("WordProbe.detect", "WordProbe.AtMost.cross"),
      ("WordProbe.detect", "WordProbe.Budget.left"),
      ("WordProbe.detect", "WordProbe.Budget.right"),
      ("WordProbe.costs", "WordProbe.factor"),
      ("WordProbe.detect_rank", "WordProbe.costs"),
      ("WordProbe.detect_rank", "WordProbe.detect"),
      ("WordProbe.Hidden.increment", "WordProbe.Hidden.early_kernel"),
      ("WordProbe.Hidden.increment", "WordProbe.Hidden.rows_le"),
      ("WordProbe.Hidden.profile_bound", "WordProbe.Hidden.increment"),
      ("WordProbe.Hidden.detect", "WordProbe.detect_rank"),
      ("WordProbe.Hidden.detect", "WordProbe.Hidden.profile_bound"),
      ("WordProbe.Hidden.all_words", "WordProbe.Hidden.detect"),
      ("WordProbe.Sharp.costed_pairs", "WordProbe.Sharp.fits_pair"),
      ("WordProbe.Sharp.costed_pairs", "WordProbe.Sharp.Need.prepend"),
      ("WordProbe.Sharp.costed", "WordProbe.Sharp.costed_pairs"),
      ("WordProbe.Sharp.staircase", "WordProbe.Sharp.costed"),
      ("WordProbe.Sharp.staircase", "WordProbe.block_cost"),
      ("WordProbe.Sharp.staircase", "WordProbe.Hidden.detect"),
      ("WordProbe.realize", "WordProbe.running"),
      ("WordProbe.realize_affinely", "WordProbe.hull_affine"),
      ("WordProbe.Sharp.bounded", "WordProbe.Sharp.staircase"),
      ("WordProbe.Sharp.bounded", "WordProbe.Hidden.hull_cost"),
      ("WordProbe.Sharp.exact_model", "WordProbe.Sharp.bounded"),
      ("WordProbe.Sharp.exact_model", "WordProbe.Hidden.detect")] do
    let some (.thmInfo th) := e.find? caller.toName | throwError "not a theorem: {caller}"
    unless th.value.getUsedConstantsAsSet.contains callee.toName do
      throwError "missing proof edge: {caller} → {callee}"
    IO.println s!"USED\t{caller}\t{callee}"
