import Lean.Util.CollectAxioms
import Lean.Util.ForEachExpr
import Lean.Elab.Command
import Lean.DeclarationRange

/-! Append the commands after importing the chosen targets.
Count by the *defining module*, so private lemmas and generated
auxiliaries are included regardless of their namespace. -/
open Lean Elab Command
set_option maxHeartbeats 0

/-- Within one expression count each subexpression once, with the
same equality as Lean's Expr.forEach. No unfolding or pointer counts. -/
private def subterms (e : Expr) : IO Nat := do
  let seen ← IO.mkRef 0
  e.forEach fun _ => seen.modify (· + 1)
  seen.get

elab "#closure " tag:str roots:ident+ : command => do
  let env ← getEnv
  let names := roots.map (·.getId)
  let some dest ← IO.getEnv "PD_STATS" | throwError "Set PD_STATS to the output directory"
  let base := System.FilePath.mk dest / tag.getString
  let mut types := #[]
  for n in names do
    let some ci := env.find? n | throwError "Cannot find {n}"
    unless ci.isTheorem do throwError "No theorem {n}"
    types := types.push s!"{n}\t{ci.levelParams}\t{(repr ci.type).pretty 1000000}\n"
  IO.FS.writeFile (base.withExtension "types") (String.join types.toList)
  let (_, s) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for ax in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  let mut used : NameSet := {}
  let mut rows := #[]
  let mut nodes := #[]
  let measure := #["public6", "short6", "common6", "initialHull", "hull", "all"].contains tag.getString
  for c in s.visited do
    let some i := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`PolygonDissection).isPrefixOf m do continue
    used := used.insert m
    let r ← liftCoreM <| findDeclarationRanges? c
    let (lo, hi) := match r with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    let some ci := env.find? c | throwError "Missing declaration {c}"
    rows := rows.push s!"{m}\t{c}\t{lo}\t{hi}\t{ci.isTheorem}\t{c.isInternal}"
    if measure then
      let t ← subterms ci.type
      let v ← match ci.value? true with | some val => subterms val | none => pure 0
      nodes := nodes.push s!"{m}\t{c}\t{t}\t{v}"
  let mut mods : NameSet := {}
  for n in names do
    let some i := env.getModuleIdxFor? n | throwError "Expected imported root {n}"
    mods := mods.insert env.header.moduleNames[i.toNat]!
  for i in [:env.header.moduleNames.size] do
    let j := env.header.moduleNames.size - i - 1
    if mods.contains env.header.moduleNames[j]! then
      for src in env.header.moduleData[j]!.imports do
        if (`PolygonDissection).isPrefixOf src.module then
          mods := mods.insert src.module
  for m in used do
    unless mods.contains m do throwError "Missing module {m}"
  for m in env.header.moduleNames do
    if (`PolygonDissection).isPrefixOf m && !mods.contains m then
      throwError "Unexpected import outside the roots' closure: {m}"
  let sorted (xs : Array String) := String.intercalate "\n" (xs.qsort (· < ·)).toList ++ "\n"
  if measure then
    IO.FS.writeFile (base.withExtension "nodes") (sorted nodes)
  IO.FS.writeFile (base.withExtension "tsv") (sorted rows)
  IO.FS.writeFile (base.withExtension "imports") (sorted (mods.toList.toArray.map toString))
  logInfo m!"{tag.getString} {rows.size} constants, {used.toList.length} term modules, {mods.toList.length} imports"
  logInfo m!"axioms {s.axioms.qsort (fun a b => a.toString < b.toString)}"
