import Statements
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Direct references, for the article's source map. Use the same type, value
and constructor edges as Lean 4.19's CollectAxioms. Record individual edges
so the presence of one name between two others can be tested. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let some path ← IO.getEnv "PD_STATS" | throwError "Set PD_STATS"
  let out := System.FilePath.mk path
  let inputs ← IO.FS.readFile "research/regular-polygons/three-piece/all.lean.in"
  let some block := inputs.splitOn "\n" |>.find? (·.startsWith "#closure \"all\" ")
    | throwError "Missing list of 34 statements"
  let names := ((block.splitOn " ").drop 2).map String.toName
  let statements ← IO.FS.readFile (out / "statements.txt")
  let article := statements.splitOn "\n" |>.filterMap fun line =>
    ((line.splitOn "'")[1]?).map String.toName
  unless names.length == 34 && article.length == 5 do throwError "Unexpected root count"
  let env ← getEnv
  let (_, s) := (((names ++ article).forM CollectAxioms.collect).run env).run {}
  let localName := fun n => match env.getModuleIdxFor? n with
    | none => false
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      m == `Statements || (`PolygonDissection).isPrefixOf m
  let kernel := env.checked.get
  let mut rows := #[]
  for c in s.visited do
    unless localName c do continue
    let some info := kernel.find? c | throwError "Missing declaration {c}"
    if info.isAxiom then throwError "Unexpected project axiom {c}"
    let refs := #[("type", info.type.getUsedConstants),
      ("value", (info.value? true).map Expr.getUsedConstants |>.getD #[]),
      ("ctor", match info with | .inductInfo v => v.ctors.toArray | _ => #[])]
    for (label, deps) in refs do
      for d in deps do
        if localName d then rows := rows.push s!"{c}\t{label}\t{d}"
  IO.FS.writeFile (out / "article.refs") (String.intercalate "\n" rows.toList ++ "\n")
