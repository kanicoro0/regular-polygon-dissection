import PolygonDissection.Research.MeasureDissection
import PolygonDissection.Research.TriangleSquare
import Lean.Util.CollectAxioms

/-! Check the imported research modules, including private helpers and
generated constants. Also show the types and individual dependencies
of the main mathematical statements. -/
open Lean Elab Command
open PolygonDissection.Research PolygonDissection.Research.RowGraph

set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let expected := #[
    `PolygonDissection.Research.Filling.Atomize,
    `PolygonDissection.Research.Filling.Chambers,
    `PolygonDissection.Research.Filling.Circuit,
    `PolygonDissection.Research.Filling.Coarsen,
    `PolygonDissection.Research.Filling.Components,
    `PolygonDissection.Research.Filling.Domains,
    `PolygonDissection.Research.Filling.Envelope,
    `PolygonDissection.Research.Filling.Essential,
    `PolygonDissection.Research.Filling.Frontier,
    `PolygonDissection.Research.Filling.Layer,
    `PolygonDissection.Research.Filling.Partition,
    `PolygonDissection.Research.Filling.Trace,
    `PolygonDissection.Research.RegularDissection,
    `PolygonDissection.Research.InteriorDissection,
    `PolygonDissection.Research.MeasureDissection,
    `PolygonDissection.Research.TriangleSquare]
  -- The independent row estimates and the previous case analysis
  -- must stay out of this import graph, even as unused imports.
  let forbidden := #[`PolygonDissection.Research.RowGraph.Ribbon,
    `PolygonDissection.Research.RowGraph.Assembly,
    `PolygonDissection.Research.RowGraph.Reading,
    `PolygonDissection.Research.RowGraph.Measured,
    `PolygonDissection.Research.RowGraph.Transport,
    `PolygonDissection.Research.RowGraph.Obstruction,
    `PolygonDissection.Research.RowGraph.Profile,
    `PolygonDissection.Research.RowGraph.RibbonComparison,
    `PolygonDissection.Research.RowGraph.ReturnCost]
  let mut roots := #[]
  let mut modules := #[]
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    let rest := m.toString
    if forbidden.contains m || rest.startsWith "PolygonDissection.Exterior" ||
        (`PolygonDissection.DissectionTheorem).isPrefixOf m ||
        (`PolygonDissection.InteriorConnectedTheorem).isPrefixOf m ||
        (`PolygonDissection.Research.Completion).isPrefixOf m then
      throwError "unexpected dependency {m}"
    if expected.contains m then
      modules := modules.push m
      roots := roots ++ env.header.moduleData[i]!.constNames
  let ordered (xs : Array Name) := xs.qsort fun a b => a.toString < b.toString
  for m in ordered modules do logInfo m!"module {m}"
  if modules.size != expected.size || roots.isEmpty then throwError "incomplete research import"
  -- Lean also emits unsafe code-generator declarations (including
  -- _spec_ helpers). They are not mathematical roots. Nothing is
  -- filtered from the transitive dependency check below.
  let safeRoots := roots.filter fun n => (env.find? n).any (!·.isUnsafe)
  unless roots.all (fun n => (env.find? n).isSome) do throwError "missing declaration"
  let (_, s) := ((safeRoots.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in s.axioms do
    if !allowed.contains ax then throwError "unexpected axiom {ax}"
  let publicThms := safeRoots.filter fun n => (`PolygonDissection.Research).isPrefixOf n && !n.isInternal &&
    ((env.find? n).any (·.isTheorem))
  logInfo m!"modules {modules.size}, safe roots {safeRoots.size}, unsafe compiler constants {roots.size - safeRoots.size}"
  logInfo m!"axiom union {ordered s.axioms}"
  let mut used : NameSet := {}
  let mut count := 0
  for n in s.visited do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if (`PolygonDissection).isPrefixOf m then
        used := used.insert m
        count := count + 1
  logInfo m!"PD term closure {used.toList.length} modules, {count} constants"
  for m in ordered used.toList.toArray do logInfo m!"dependency {m}"
  for th in ordered publicThms do logInfo m!"theorem {th}"

#check @Equiangular.bound
#check @regular_polygon_bound
#check @RegularHull.intrinsic
#check @Regular.bound
#check @regular_polygon_four
#check @no_three_regular
#check @RegularHull.no_three
#check @small_regular_congruent
#check @regular_polygon_four_interior
#check @no_three_regular_interior
#check @small_regular_congruent_interior
#check @small_regular_iff
#check @small_regular_iff_interior
#check @RegularHull.no_three_interior
#check @regular_components
#check @regular_polygon_four_of_preconnected
#check @RegularHull.no_three_of_preconnected
#check @TriangleSquare.Simple.normalized
#check @TriangleSquare.Simple.arbitraryScale
#check @TriangleSquare.Simple.equalArea
#check @TriangleSquare.InteriorConnected.normalized
#check @TriangleSquare.InteriorConnected.arbitraryScale
#check @TriangleSquare.InteriorConnected.equalArea
#check @triangle_square_bound
#check @hexagon_candidates
#check @regular_congruent
#check @no_triangle_hexagon
#check @no_square_hexagon
#check @TriangleSquare.Simple.placed
#check @TriangleSquare.InteriorConnected.placed
#check @regular_components_ae
#check @small_regular_congruent_ae
#check @regular_polygon_four_ae
#check @Filling.near_star
#check @Filling.local_line
#check @Filling.touches
#check @Filling.no_endpoint
#check @Filling.other_neighbor
#check @Filling.shared_patch
#check @Filling.connected_of_trace
#check @Filling.separates
#check @Filling.circuit_boundary
#check @Filling.inside
#check @Filling.outside
#check @Filling.determined
#check @Filling.interior_piece
#check @Filling.chambers
#check @Filling.SegmentCover.polygonal
#check @Filling.Envelope.minimal
#check @Filling.Envelope.unique
#check @Filling.Envelope.transport
#check @Filling.Envelope.connected
#check @Filling.Envelope.simple
#check @Filling.area_partition
#check @Filling.Partition.equal_area
#check @Filling.Partition.layer
#check @Filling.Layer.match_outer
#check @Filling.coarsen
#check @Filling.at_most_iff
#check @Filling.reduce
#check @Filling.components_embed
#check @Filling.components_finite
#check @Filling.components_anti
#check @Filling.atom_cover_dense
#check @Filling.atomize_dense
#check @Filling.atomize
#check @Filling.atomize_ae
#check @Filling.SegmentCover.same_core
#check @Filling.SegmentCover.minimal
#check @Filling.atomize_core

#print axioms Equiangular.bound
#print axioms regular_polygon_bound
#print axioms RegularHull.intrinsic
#print axioms Regular.bound
#print axioms regular_polygon_four
#print axioms no_three_regular
#print axioms RegularHull.no_three
#print axioms small_regular_congruent
#print axioms regular_polygon_four_interior
#print axioms no_three_regular_interior
#print axioms small_regular_congruent_interior
#print axioms small_regular_iff
#print axioms small_regular_iff_interior
#print axioms RegularHull.no_three_interior
#print axioms regular_components
#print axioms regular_polygon_four_of_preconnected
#print axioms RegularHull.no_three_of_preconnected
#print axioms TriangleSquare.Simple.normalized
#print axioms TriangleSquare.Simple.arbitraryScale
#print axioms TriangleSquare.Simple.equalArea
#print axioms TriangleSquare.InteriorConnected.normalized
#print axioms TriangleSquare.InteriorConnected.arbitraryScale
#print axioms TriangleSquare.InteriorConnected.equalArea
#print axioms triangle_square_bound
#print axioms hexagon_candidates
#print axioms regular_congruent
#print axioms no_triangle_hexagon
#print axioms no_square_hexagon
#print axioms TriangleSquare.Simple.placed
#print axioms TriangleSquare.InteriorConnected.placed
#print axioms regular_components_ae
#print axioms small_regular_congruent_ae
#print axioms regular_polygon_four_ae
#print axioms Filling.near_star
#print axioms Filling.local_line
#print axioms Filling.touches
#print axioms Filling.no_endpoint
#print axioms Filling.other_neighbor
#print axioms Filling.shared_patch
#print axioms Filling.connected_of_trace
#print axioms Filling.separates
#print axioms Filling.circuit_boundary
#print axioms Filling.inside
#print axioms Filling.outside
#print axioms Filling.determined
#print axioms Filling.interior_piece
#print axioms Filling.chambers
#print axioms Filling.SegmentCover.polygonal
#print axioms Filling.Envelope.minimal
#print axioms Filling.Envelope.unique
#print axioms Filling.Envelope.transport
#print axioms Filling.Envelope.connected
#print axioms Filling.Envelope.simple
#print axioms Filling.area_partition
#print axioms Filling.Partition.equal_area
#print axioms Filling.Partition.layer
#print axioms Filling.Layer.match_outer
#print axioms Filling.coarsen
#print axioms Filling.at_most_iff
#print axioms Filling.reduce
#print axioms Filling.components_embed
#print axioms Filling.components_finite
#print axioms Filling.components_anti
#print axioms Filling.atom_cover_dense
#print axioms Filling.atomize_dense
#print axioms Filling.atomize
#print axioms Filling.atomize_ae
#print axioms Filling.SegmentCover.same_core
#print axioms Filling.SegmentCover.minimal
#print axioms Filling.atomize_core
