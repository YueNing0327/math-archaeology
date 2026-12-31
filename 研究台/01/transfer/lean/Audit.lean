/-
SPDX-License-Identifier: Apache-2.0
Adapted from the local capacity bridge audit. Check declaration types, proof
constants and all transitive axioms in the exact seven target modules.
-/
import Readout
import Conjectures.Legendre.LiLiuRampFloor
import Conjectures.QuadraticPrimes.LiLiuRampFloor
import Lean

open Lean
open Lean.Meta in
run_meta do
  let ns := "DeskTransfer."
  let a := "Conjectures.MolsTen.SumsetIntegerLowerBound"
  let b := "Conjectures.Goldbach.AcantIntsumG2"
  let c := "Conjectures.MolsTen.ShannonProductIndependentSetCertificate"
  let d := "Conjectures.ZeroErrorCodes.ProductIndependentSetCertificate"
  let e := "Conjectures.Legendre.LiLiuRampFloor"
  let f := "Conjectures.QuadraticPrimes.LiLiuRampFloor"
  for (x, y, want) in [(a,b,true),(ns ++ "toMols",a,true),
      (ns ++ "toGoldbach",b,true),(ns ++ "toShannon",c,true),
      (d,c,false),(e,f,false)] do
    let X ← getConstInfo x.toName
    let Y ← getConstInfo y.toName
    let same ← withTransparency .all (isDefEq X.type Y.type)
    unless same == want do throwError "type comparison failed: {x}, {y}"
    IO.println s!"TYPE\t{x}\t{y}\t{same}"
  for (x,y) in [(ns ++ "toMols", b), (ns ++ "toGoldbach", a),
      (ns ++ "toShannon", d), (ns ++ "exact_readout", d),
      (ns ++ "additive_readout", ns ++ "exact_readout"),
      (ns ++ "additive_readout", a)] do
    let .thmInfo th ← getConstInfo x.toName | throwError "expected a theorem: {x}"
    unless th.value.getUsedConstantsAsSet.contains y.toName do
      throwError "missing proof edge: {x} → {y}"
    IO.println s!"USED\t{x}\t{y}"
  let env ← getEnv
  let mut entries := #[]
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!.toString
    if [a,b,c,d,e,f,"Readout"].contains mod then entries := entries.push (n,mod)
  for (n,mod) in entries.qsort (fun x y => x.1.toString < y.1.toString) do
    let axs ← collectAxioms n
    IO.println s!"AXIOMS\t{mod}\t{n}\t{String.intercalate "," (axs.toList.map toString)}"
  IO.println s!"TOTAL\t{entries.size}"
