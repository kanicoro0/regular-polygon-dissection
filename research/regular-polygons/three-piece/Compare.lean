import Lean.Util.CollectAxioms
import Lean.Environment
import Lean.Util.Path

/-! Compare the six public statements in two disjoint import environments.
Pass the other tree's .lake/build/lib/lean directory. With 'research',
compare the earlier global proof and its triangle-square backend.
The old proof never enters the import graph of the new one. -/
open Lean

private def sameSignature (x y : ConstantInfo) : Bool :=
  x.levelParams == y.levelParams && x.type.equal y.type

private def sameValue (x y : ConstantInfo) : Bool :=
  match x.value? true, y.value? true with
  | none, none => true
  | some a, some b => a.equal b
  | _, _ => false

def main (args : List String) : IO Unit := do
  let research := args.drop 1 == ["research"]
  let [dir] := args.take (if research then 1 else args.length)
    | throw <| IO.userError "expected build directory [research]"
  let root := System.FilePath.mk dir
  let oldName := if research then `PolygonDissection.Research.Completion.ShortTheorems
    else `PolygonDissection.InteriorConnectedTheorem
  let newName := `PolygonDissection.Research.TriangleSquare
  let imports (n : Name) : Array Import :=
    if research then #[{module := n}, {module := `PolygonDissection.Research.RegularDissection}]
    else #[{module := n}]
  initSearchPath (← findSysroot)
  let current ← importModules (imports newName) {}
  if current.header.moduleNames.contains oldName then throw <| IO.userError "old proof imported"
  searchPathRef.modify (root :: ·)
  for src in imports oldName do
    unless (← findOLean src.module) == root / (System.mkFilePath (src.module.toString.splitOn ".")).withExtension "olean" do
      throw <| IO.userError s!"unexpected baseline module path {src.module}"
  let baseline ← importModules (imports oldName) {}
  if baseline.header.moduleNames.contains newName then throw <| IO.userError "new proof imported"
  let pairs := if research then [(oldName ++ `Simple, newName ++ `Simple),
    (oldName ++ `InteriorConnected, newName ++ `InteriorConnected)]
    else [(`PolygonDissection.DissectionTheorem, newName ++ `Simple),
    (oldName, newName ++ `InteriorConnected)]
  let mut goals := #[]
  for (p, q) in pairs do
    for tag in [`normalized, `arbitraryScale, `equalArea] do
      goals := goals.push (p ++ tag, q ++ tag)
  if research then
    for tag in [`RegularHull.no_three, `triangle_square_bound, `no_triangle_hexagon,
        `no_square_hexagon, `regular_polygon_bound] do
      let n := `PolygonDissection.Research.RowGraph ++ tag
      goals := goals.push (n,n)
  let mut roots := #[]
  for (p,q) in goals do
    let some x := baseline.find? p | throw <| IO.userError s!"missing {p}"
    let some y := current.find? q | throw <| IO.userError s!"missing {q}"
    unless x.isTheorem && y.isTheorem && sameSignature x y do
      throw <| IO.userError s!"different types: {x.name}, {y.name}"
    IO.println s!"same type {x.name} = {y.name}"
    roots := roots ++ x.type.getUsedConstants
  let (_, used) := ((roots.forM Lean.CollectAxioms.collect).run baseline).run {}
  let mut count := 0
  for n in used.visited do
    let some i := baseline.getModuleIdxFor? n | continue
    let m := baseline.header.moduleNames[i.toNat]!
    unless (`PolygonDissection).isPrefixOf m do continue
    let some x := baseline.find? n | throw <| IO.userError s!"unknown original {n}"
    let some y := current.find? n | throw <| IO.userError s!"unknown replacement {n}"
    unless sameSignature x y && sameValue x y do
      throw <| IO.userError s!"changed signature dependency {n}"
    count := count + 1
  if count == 0 then throw <| IO.userError "empty signature closure"
  IO.println s!"{goals.size} theorem types identical, {count} common PD constants in statement closure"
