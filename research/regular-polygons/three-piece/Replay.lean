import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.Path

/-! Send the PD constants of a theorem (or several) through the kernel
again, starting from a separate environment containing Mathlib only.
With 'modules', replay every safe, non-partial PD declaration
in import order. Between modules keep exactly the checked kernel state.
This drops the elaborator index of private names, which is module-local.
Usage in verify.sh. -/
open Lean

private def validateAxioms (s : Lean.CollectAxioms.State) : IO Unit := do
  for ax in s.axioms do
    unless #[`Classical.choice, `propext, `Quot.sound].contains ax do
      throw <| IO.userError s!"unexpected axiom {ax}"

private def unchanged (a b : ConstantInfo) :=
  a.name == b.name && a.levelParams == b.levelParams && a.type == b.type &&
    a.value? true == b.value? true

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let entire := args.head? == some "modules"
  let args := if entire then args.drop 1 else args
  let modules := args.takeWhile (· != "+")
  let goals := (args.drop (modules.length + 1)).map String.toName
  if goals.isEmpty || modules.isEmpty then throw <| IO.userError "expected MODULE... + NAME..."
  let original ← importModules (modules.toArray.map fun s => {module := s.toName}) {}
  let base ← importModules #[{module := `Mathlib}] {}
  if base.header.moduleNames.any (`PolygonDissection).isPrefixOf then
    throw <| IO.userError "PD in replay base"
  for n in goals do
    unless (original.find? n).any (·.isTheorem) do throw <| IO.userError s!"unknown theorem {n}"
  let (_, s) := ((goals.forM Lean.CollectAxioms.collect).run original).run {}
  let mut checked := base
  let mut reached := 0
  let mut mods := 0
  let mut size := 0
  let mut skipped := 0
  let mut repeated := 0
  let mut partialCount := 0
  let mut names := #[]
  for i in [:original.header.moduleNames.size] do
    let m := original.header.moduleNames[i]!
    unless (`PolygonDissection).isPrefixOf m do continue
    mods := mods + 1
    let mut chosen : Std.HashMap Name ConstantInfo := {}
    for ci in original.header.moduleData[i]!.constants do
      let n := ci.name
      if !entire && !s.visited.contains n then continue
      if ci.isUnsafe || ci.isPartial then
        if s.visited.contains n then throw <| IO.userError s!"unsafe or partial dependency {n}"
        unless n.isInternal do throw <| IO.userError s!"non-internal unsafe or partial declaration {n}"
        if ci.isPartial then
          IO.println s!"Generated partial declaration {n}"
          partialCount := partialCount + 1
        skipped := skipped + 1
        continue
      if ci.isAxiom then throw <| IO.userError s!"PD axiom {n}"
      if base.contains n then throw <| IO.userError s!"overlapping constant {n}"
      if let some prior := checked.toKernelEnv.find? n then
        unless unchanged ci prior do throw <| IO.userError s!"inconsistent repeated name {n}"
        repeated := repeated + 1
        continue
      if s.visited.contains n then reached := reached + 1
      if entire then names := names.push n
      chosen := chosen.insert n ci
    if chosen.isEmpty then continue
    let next ← Environment.replay chosen checked
    for (n, ci) in chosen do
      unless (next.toKernelEnv.find? n).any (unchanged ci) do
        throw <| IO.userError s!"changed or missing declaration {n} from {m}"
    size := size + chosen.size
    checked := Environment.ofKernelEnv next.toKernelEnv
  if reached == 0 then throw <| IO.userError "empty proof"
  for n in s.visited do
    unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"missing dependency {n}"
  IO.println s!"PD imports {mods}, root dependencies {reached}, replay {size}, skipped {skipped}, repeated {repeated}"
  for n in goals do
    let some a := checked.toKernelEnv.find? n | throw <| IO.userError s!"missing theorem {n}"
    let some b := original.find? n | throw <| IO.userError s!"unknown theorem {n}"
    unless a.isTheorem && a.type == b.type && a.value? == b.value? do
      throw <| IO.userError s!"changed theorem {n}"
  let (_, finish) := ((goals.forM Lean.CollectAxioms.collect).run checked).run {}
  unless finish.visited.toList.all s.visited.contains && s.visited.toList.all finish.visited.contains do
    throw <| IO.userError "changed dependencies"
  unless s.axioms == finish.axioms do throw <| IO.userError "changed axioms"
  validateAxioms finish
  if entire then
    -- Even declarations unused by this proof are checked for unexpected
    -- axioms.  Repeated names were compared when advancing the kernel.
    let (_, all) := ((names.forM Lean.CollectAxioms.collect).run checked).run {}
    validateAxioms all
    IO.println s!"Module audit {names.size} unique safe declarations, {skipped - partialCount} internal unsafe, {partialCount} internal partial, axioms {all.axioms.qsort (fun a b => a.toString < b.toString)}"
  IO.println s!"Replayed {goals.length} theorems, axioms {finish.axioms.qsort (fun a b => a.toString < b.toString)}"
