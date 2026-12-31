/- Syntax only. No command in the scanned files is elaborated or executed. -/
import Mathlib
open Lean
open scoped ENNReal Topology

partial def usesOf (stx : Syntax) (map : FileMap) : Array Json := Id.run do
  let mut out := #[]
  if stx.isIdent && stx.getId.toString.startsWith "Conjectures." then
    let p := map.toPosition stx.getPos?.get!
    out := out.push (toJson (stx.getId.toString, p.line, p.column))
  for child in stx.getArgs do
    out := out ++ usesOf child map
  return out

run_cmd do
  let env ← getEnv
  let opts ← getOptions
  let some dir ← IO.getEnv "REVIEW_PARSER_INPUT" | throwError "run verify.py --project ..."
  let mut out := #[]
  for file in (← System.FilePath.readDir dir) do
    if !file.fileName.endsWith ".txt" then continue
    let source ← IO.FS.readFile file.path
    let context := Parser.mkInputContext source file.fileName
    let (cmd, _, msgs) := Parser.parseCommand context {env, options:=opts} {} {}
    if msgs.hasErrors then
      let err ← msgs.toList.mapM fun m => m.data.toString
      out := out.push (Json.mkObj [("file",toJson file.fileName),("error",toJson err)])
      continue
    let t := cmd[1]
    if t.getKind != `Lean.Parser.Command.theorem || t[3].getKind != `Lean.Parser.Command.declValSimple then
      throwError "unexpected command shape at {file.fileName}: {cmd.getKind} / {t.getKind} / {t[3].getKind}"
    let m := context.fileMap
    let p := m.toPosition t[3].getPos?.get!
    let q := m.toPosition t[3].getTailPos?.get!
    let row := Json.mkObj [("file", toJson file.fileName), ("name",toJson t[1][0].getId.toString),
      ("value_line", toJson p.line), ("value_column", toJson p.column), ("end",toJson q.line),
      ("end_column",toJson q.column),
      ("signature",toJson (usesOf t[2] m)), ("body",toJson (usesOf t[3] m))]
    out := out.push row
  IO.FS.writeFile (System.FilePath.mk dir / "syntax.json") (toJson out).compress
