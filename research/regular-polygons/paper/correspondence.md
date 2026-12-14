# Reading the paper alongside Lean

The manuscript ([English](regular-polygons.pdf) · [日本語](../paper-ja/regular-polygons-ja.pdf))
is written in the order of the mathematical arguments. The [Lean client](Statements.lean) places
the hypotheses of the three main theorems next to their actual conclusions, including
the finite set of physical boundary changes. The tables give selected declarations in
the transitive dependencies of the specified results. A link means that the declaration
occurs in that proof or its statement. A row may combine several statements, change
the order of an argument or use a mathematically equivalent proof.

The [offline guide](proof-guide.html) includes the actual source excerpts for
all 219 linked PD declarations and the article's reference paths. To use it,
open the HTML file from an extracted bundle and keep both paper folders together. The page links for the two languages use the same LaTeX labels.

## How to read the links

The table gives LaTeX labels as well as printed numbers. Lean names omit the
common prefix `PolygonDissection.Research.RowGraph.`, or the applicable shorter
prefix `PolygonDissection.Research.` or `PolygonDissection.`. Each link leads to
the exact defining file and line range. Closure identifiers are the names in
[the measurements](../three-piece/current.tsv).

| Closure | What is followed |
| --- | --- |
| `regular` | `regular_polygon_four`, the four-piece lower bound for all different side counts with simple pieces |
| `bound` | `Regular.bound`, the side-count inequality for arbitrary piece counts |
| `candidates` | `regular_polygon_candidates`, the ordered reduction with the two-change test |
| `pair36`, `pair46`, `regularTS` | `no_triangle_hexagon`, `no_square_hexagon`, `triangle_square_bound` respectively |
| `common6` | The six [triangle–square comparisons](../three-piece/comparison.txt), with exactly the released types |
| `interior` | `regular_polygon_four_interior` |
| `essential` | The three results in [MeasureDissection](../../../PolygonDissection/Research/MeasureDissection.lean) |
| `all` | The 34 named roots in the **first** block of [all.lean.in](../three-piece/all.lean.in), including the exact-cover and hull variants |

The closure of a named result can be smaller than the closure of the module
where it is proved. For example, the general theorem and `Regular.bound`
share `Diagram.bound`. The former goes through the candidate calculation
instead of calling the latter wrapper. Similarly, the three pair entries
have intermediate convexity arguments, which the general theorem supplies.
The direct triangle–square proof establishes the bound for any two positive
scales. The area premises of the released types can therefore be retained
unchanged in the comparison.

## Entries and graphs

| Article | Closure | Lean landmarks | Interpretation |
| --- | --- | --- | --- |
| Section 1<br>`sec:intro` | `all` | [`ProblemStatement.CommonDissection`](../../../PolygonDissection/ProblemStatement.lean#L92-L104)<br>[`ProblemStatement.SimplePolygon`](../../../PolygonDissection/ProblemStatement.lean#L77-L81)<br>[`ProblemStatement.InteriorConnectedPolygon`](../../../PolygonDissection/ProblemStatement.lean#L56-L59) | The two hosts in H,G may be placed independently. Simple refers to one embedded boundary. Each motion preserves squared distance and can reverse orientation. |
| Thm. 1.1<br>`thm:three` | `all` | [`small_regular_iff`](../../../PolygonDissection/Research/InteriorDissection.lean#L32-L37)<br>[`small_regular_iff_interior`](../../../PolygonDissection/Research/InteriorDissection.lean#L39-L41) | Both directions with unrestricted scales. The case of equal side counts uses area and congruence. |
| Thm. 1.1<br>`thm:three` | `regular` | [`regular_polygon_four`](../../../PolygonDissection/Research/RegularDissection.lean#L46-L54)<br>[`hexagon_candidates`](../../../PolygonDissection/Research/RegularDissection.lean#L27-L34) | The ordered proof calls the triangle–square exclusion first. Swapping the hosts covers the reverse order. |
| Thm. 1.1<br>`thm:three` | `all` | [`RegularHull.no_three`](../../../PolygonDissection/Research/RegularDissection.lean#L62-L67)<br>[`RegularHull.no_three_interior`](../../../PolygonDissection/Research/InteriorDissection.lean#L44-L50) | The coordinate input uses two centres and nonzero complex radius vectors. |
| Thm. 1.2<br>`thm:many` | `bound` | [`A`](../../../PolygonDissection/Research/RowGraph/Weights.lean#L13-L13)<br>[`W`](../../../PolygonDissection/Research/RowGraph/Weights.lean#L14-L14)<br>[`Regular.bound`](../../../PolygonDissection/Research/RowGraph/IntrinsicBound.lean#L23-L27) | The inequality is rearranged to avoid subtraction in the natural numbers. It is proved without the final pair exclusions. |
| Thm. 1.2<br>`thm:many` | `candidates` | [`Joint`](../../../PolygonDissection/Research/RowGraph/RimContact.lean#L19-L21)<br>[`Diagram.equality`](../../../PolygonDissection/Research/RowGraph/Equality.lean#L24-L35)<br>[`Diagram.exterior_contacts`](../../../PolygonDissection/Research/RowGraph/Equality.lean#L38-L45) | The assumption on the gcd is strict and the two counts use physical points. The client many also derives this for the original labelled family. |
| Eq. 1.2<br>`eq:square` | `candidates` | [`A_cases`](../../../PolygonDissection/Research/RowGraph/Weights.lean#L16-L27)<br>[`needs_three`](../../../PolygonDissection/Research/RowGraph/FewContacts.lean#L33-L41)<br>[`Tiling.joint_lower`](../../../PolygonDissection/Research/RowGraph/SingleOwner.lean#L158-L160)<br>[`Diagram.room_at_equality`](../../../PolygonDissection/Research/RowGraph/FewContacts.lean#L59-L64) | The square bound in the client uses the first three ingredients and the two-contact restriction directly. The diagram lemma combines the same estimates for both rims in the candidate calculation. |
| Thm. 1.3<br>`thm:ae` | `all` | [`Filling.SegmentCover`](../../../PolygonDissection/Research/Filling/Chambers.lean#L11-L14)<br>[`regular_components`](../../../PolygonDissection/Research/InteriorDissection.lean#L52-L64)<br>[`regular_polygon_four_of_preconnected`](../../../PolygonDissection/Research/InteriorDissection.lean#L66-L72) | Exact covers, possibly mixed boundary conventions, components before regularization. |
| Thm. 1.3<br>`thm:ae` | `essential` | [`InteriorScope.core`](../../../PolygonDissection/InteriorScope.lean#L11-L11)<br>[`regular_components_ae`](../../../PolygonDissection/Research/MeasureDissection.lean#L27-L30)<br>[`regular_polygon_four_ae`](../../../PolygonDissection/Research/MeasureDissection.lean#L38-L45) | Agreement and disjointness almost everywhere in both placements. Components after regularization. |
| Section 2<br>`sec:graphs` | `regular` | [`RegularHull.intrinsic`](../../../PolygonDissection/Research/RowGraph/Intrinsic.lean#L50-L55)<br>[`Regular.convex`](../../../PolygonDissection/Research/RowGraph/Intrinsic.lean#L59-L61) | Lean recovers the convex hull from intrinsic corners. The upper theorem derives convexity. |
| Section 2<br>`sec:graphs` | `bound` | [`Equiangular.convex`](../../../PolygonDissection/Research/RowGraph/Convexity.lean#L131-L132) | For the general bound even the equal-side hypothesis is unnecessary to infer convexity. |
| Section 2<br>`sec:graphs` | `regular` | [`Secant.dissection`](../../../PolygonDissection/Research/RowGraph/AngularEuler.lean#L86-L125)<br>[`diagram_of_dissection`](../../../PolygonDissection/Research/RowGraph/FromDissection.lean#L53-L64)<br>[`Diagram.of_tilings`](../../../PolygonDissection/Research/RowGraph/Diagram.lean#L58-L62) | The input is converted to a real subdivision with an exterior face, then two tilings with the actual motions. An intermediate convexity parameter is supplied above. |
| Eq. 2.1<br>`eq:masses` | `regular` | [`Secant.vertex_sum`](../../../PolygonDissection/Research/RowGraph/AngularEuler.lean#L28-L50)<br>[`Diagram.bipartite`](../../../PolygonDissection/Research/RowGraph/Diagram.lean#L193-L221) | The degree of a position counts owners with a true corner there, excluding a possible straight-through owner. |
| Lemma 2.1<br>`lem:angle` | `regular` | [`Diagram.euler_marks`](../../../PolygonDissection/Research/RowGraph/Ledger.lean#L95-L104)<br>[`Diagram.component_units`](../../../PolygonDissection/Research/RowGraph/ClusterPaths.lean#L45-L51)<br>[`single_cut`](../../../PolygonDissection/Research/RowGraph/TreeDifferences.lean#L109-L125) | The global count, component balances in integral units and a tree cut. Parallel edges are retained in the graph. A pair of them would already be a cycle. |
| Eq. 2.5<br>`eq:contacts` | `regular` | [`CornerDeletion.BipartiteAngles.shore_surplus`](../../../PolygonDissection/Research/RowGraph/Angle.lean#L88-L124)<br>[`Diagram.site_budget`](../../../PolygonDissection/Research/RowGraph/JointBudget.lean#L40-L59)<br>[`Diagram.joint_budget`](../../../PolygonDissection/Research/RowGraph/JointBudget.lean#L61-L68)<br>[`Diagram.contact_count`](../../../PolygonDissection/Research/RowGraph/JointCount.lean#L42-L47) | The shore surplus is local. Its specialization to a pure component bounds split host corners and open-side changes. |
| Eq. 2.6<br>`eq:shore` | `pair36` | [`Tiling.euler`](../../../PolygonDissection/Research/RowGraph/VertexCount.lean#L93-L107)<br>[`Tiling.mark_bound`](../../../PolygonDissection/Research/RowGraph/SideChain.lean#L118-L129)<br>[`Tiling.arm_cycle`](../../../PolygonDissection/Research/RowGraph/Apex.lean#L139-L169) | The text sums the component surplus. The formal version uses the excess of subdivision degrees. Both give at most four triangle marks when k = 3. |
| Lemma 2.2<br>`lem:connections` | `regular` | [`EndpointGeometry.chord_dichotomy`](../../../PolygonDissection/Research/EndpointGeometry/Boundary.lean#L8-L20)<br>[`Tiling.rim_iff`](../../../PolygonDissection/Research/RowGraph/Rim.lean#L59-L64)<br>[`Tiling.internal_mark`](../../../PolygonDissection/Research/RowGraph/Inner.lean#L66-L81) | A true edge can have other vertices in its interior. An internal row has a mark. |
| Lemma 2.2<br>`lem:connections` | `regular` | [`pair_free_edges`](../../../PolygonDissection/Research/RowGraph/Actual.lean#L40-L83)<br>[`PairPeriod.criterion`](../../../PolygonDissection/Research/RowGraph/PairPeriod.lean#L90-L107)<br>[`EndpointGeometry.J_vertex`](../../../PolygonDissection/Research/EndpointGeometry/TwoShores.lean#L99-L103) | The half-period of alternating involutions determines the other endpoint. Both ends of the same interval retain the actual pairing. |
| Eq. 2.7<br>`eq:row-sum` | `bound` | [`Diagram.tracks_ordered`](../../../PolygonDissection/Research/RowGraph/Drawing.lean#L136-L140)<br>[`Diagram.wiring_ordered`](../../../PolygonDissection/Research/RowGraph/WireActual.lean#L100-L103)<br>[`Tiling.gap_length`](../../../PolygonDissection/Research/RowGraph/Inner.lean#L110-L114) | A rim gap closes one ordered list combinatorially. A fold changes the bank sign. |
| Lemma 2.3<br>`lem:tree` | `regular` | [`sector_cycle`](../../../PolygonDissection/Research/RowGraph/SectorCycle.lean#L26-L51)<br>[`Diagram.physical_rule`](../../../PolygonDissection/Research/RowGraph/TreeCircuit.lean#L104-L120)<br>[`Diagram.tree_trace`](../../../PolygonDissection/Research/RowGraph/ClusterPaths.lean#L137-L154)<br>[`Diagram.tree_open`](../../../PolygonDissection/Research/RowGraph/ClusterPaths.lean#L169-L177) | Lean proves constancy of labels around the restored circuit and excludes closed circuits after cutting at the physical corners. |

## Counting and area

| Article | Closure | Lean landmarks | Interpretation |
| --- | --- | --- | --- |
| Eq. 3.1<br>`eq:roweuler` | `bound` | [`Wiring.row_euler`](../../../PolygonDissection/Research/RowGraph/RowEuler.lean#L56-L69)<br>[`Wiring.marks_mod`](../../../PolygonDissection/Research/RowGraph/RowEuler.lean#L112-L119) | Count occurrences, not distinct adjacent rows. A loop counts twice. |
| Eq. 3.2<br>`eq:rowpaths` | `bound` | [`Wiring.counted`](../../../PolygonDissection/Research/RowGraph/ReturnCount.lean#L77-L91)<br>[`Wiring.returns_le`](../../../PolygonDissection/Research/RowGraph/RowCost.lean#L45-L48) | The variable x is half the number of crossings. |
| Lemma 3.1<br>`lem:pin` | `bound` | [`Bands.relative`](../../../PolygonDissection/Research/RowGraph/GroundedRows.lean#L123-L161)<br>[`Bands.test`](../../../PolygonDissection/Research/RowGraph/PathTest.lean#L96-L125)<br>[`Bands.signed_gap`](../../../PolygonDissection/Research/RowGraph/PinBalance.lean#L59-L101)<br>[`Wiring.pinned_bound`](../../../PolygonDissection/Research/RowGraph/RowEuler.lean#L72-L109) | The paper counts independent cycle vectors after identifying the fixed rows. Lean uses orthogonality to cuts. Both recover signs at equality under the parity hypotheses. |
| Lemma 3.2<br>`lem:rank` | `bound` | [`Wiring.loops_bound`](../../../PolygonDissection/Research/RowGraph/ShorePin.lean#L52-L66)<br>[`Wiring.shore_bound`](../../../PolygonDissection/Research/RowGraph/ShorePin.lean#L68-L108)<br>[`Wiring.minimum_cost`](../../../PolygonDissection/Research/RowGraph/RowCost.lean#L57-L79) | Apply the bound to the closed circuits and then to all returns on a fixed rim. The paper writes cycle rank explicitly. |
| Prop. 3.3<br>`prop:rows` | `bound` | [`Wiring.symmetric`](../../../PolygonDissection/Research/RowGraph/RowCost.lean#L81-L93)<br>[`Wiring.side_cost`](../../../PolygonDissection/Research/RowGraph/RowCost.lean#L95-L105)<br>[`Wiring.bounds_part`](../../../PolygonDissection/Research/RowGraph/PathCosts.lean#L129-L131) | The one-sided inequality uses a linked component. On a single rim use the symmetric inequality. The displayed slacks follow by substitution. |
| Cor. 3.4<br>`cor:tight` | `bound` | [`Wiring.tight_shore`](../../../PolygonDissection/Research/RowGraph/RimParity.lean#L22-L32)<br>[`Wiring.global_payment`](../../../PolygonDissection/Research/RowGraph/RimParity.lean#L34-L50) | The tight parity implication is used in the lower bound. |
| Lemma 3.5<br>`lem:trees` | `bound` | [`Diagram.tree_two_crossings`](../../../PolygonDissection/Research/RowGraph/ClusterPaths.lean#L206-L231)<br>[`Diagram.tree_alternative`](../../../PolygonDissection/Research/RowGraph/Conditional.lean#L38-L63)<br>[`Diagram.all_on_trees`](../../../PolygonDissection/Research/RowGraph/Conditional.lean#L69-L76) | Lean separates the case of an even circuit from that of two odd circuits in one component. |
| Lemma 4.1<br>`lem:scales` | `bound` | [`UnitSigns.classification`](../../../PolygonDissection/Research/RowGraph/Conductor.lean#L161-L166)<br>[`Conjugates.sign_separation`](../../../PolygonDissection/Research/RowGraph/SignTransfer.lean#L78-L98)<br>[`Conjugates.separation`](../../../PolygonDissection/Research/RowGraph/Scale.lean#L110-L118) | A field containing both host turns but missing the length ratio suffices. See also Appendix A. |
| Eq. 4.1<br>`eq:area` | `regular` | [`Diagram.area_eq`](../../../PolygonDissection/Research/RowGraph/TreeProjection.lean#L142-L151) | The same boundary calculation with the identity map gives the ordinary area ratio. |
| Lemma 4.2<br>`lem:translation` | `regular` | [`Aligned.change_frame`](../../../PolygonDissection/Research/RowGraph/Aligned.lean#L114-L119)<br>[`Aligned.reflect`](../../../PolygonDissection/Research/RowGraph/Aligned.lean#L121-L123)<br>[`Aligned.translate`](../../../PolygonDissection/Research/RowGraph/Aligned.lean#L132-L135)<br>[`Aligned.reverse`](../../../PolygonDissection/Research/RowGraph/Aligned.lean#L145-L148) | The aligned determinants are compared edge by edge. The factor of two is immaterial. |
| Lemma 4.2<br>`lem:translation` | `regular` | [`Diagram.read_angle`](../../../PolygonDissection/Research/RowGraph/BoundaryTransfer.lean#L90-L98)<br>[`Diagram.cancel_correction`](../../../PolygonDissection/Research/RowGraph/BoundaryTransfer.lean#L119-L138)<br>[`Diagram.selected_transfer`](../../../PolygonDissection/Research/RowGraph/BoundaryTransfer.lean#L181-L202) | The Lean formulation sums corrections for selected edges in the actual subdivision, which also handles nonuniform subdivision. |
| Prop. 4.3<br>`prop:visible` | `regular` | [`Diagram.select_trees`](../../../PolygonDissection/Research/RowGraph/Selection.lean#L37-L48)<br>[`Diagram.select_cut`](../../../PolygonDissection/Research/RowGraph/Selection.lean#L70-L73)<br>[`Diagram.visible_of_separation`](../../../PolygonDissection/Research/RowGraph/TreeProjection.lean#L125-L128) | Selection by tree endpoints makes the omitted contributions cancel. This works before any absolute direction hypothesis. |
| Lemma 4.4<br>`lem:exceptional` | `pair36` | [`Diagram.three_exceptional`](../../../PolygonDissection/Research/RowGraph/Exceptional.lean#L143-L146)<br>[`Diagram.three_with_new_corner`](../../../PolygonDissection/Research/RowGraph/InscribedPiece.lean#L66-L81)<br>[`Diagram.hexagon_fresh`](../../../PolygonDissection/Research/RowGraph/InscribedPiece.lean#L84-L91)<br>[`Diagram.new_corner_six`](../../../PolygonDissection/Research/RowGraph/InscribedPiece.lean#L113-L116) | Use the centroid if just two owners are exceptional. A chord-angle calculation rules out pieces supported on host vertices alone. |
| Lemma 4.5<br>`lem:free-area` | `regularTS` | [`Diagram.free_transfer`](../../../PolygonDissection/Research/RowGraph/FreeArea.lean#L69-L85)<br>[`Diagram.ratio_mem`](../../../PolygonDissection/Research/RowGraph/FreeArea.lean#L87-L93) | Only free intervals need direction control. Whole pairs cancel in each placement. |
| Section A<br>`sec:arithmetic` | `bound` | [`UnitSigns.Agree.factor_prime`](../../../PolygonDissection/Research/RowGraph/Conductor.lean#L70-L86)<br>[`UnitSigns.Agree.exceptions`](../../../PolygonDissection/Research/RowGraph/Conductor.lean#L129-L159)<br>[`Conjugates.three_six`](../../../PolygonDissection/Research/RowGraph/Scale.lean#L62-L75)<br>[`Conjugates.four_twelve`](../../../PolygonDissection/Research/RowGraph/Scale.lean#L77-L90) | Classify possible coincidences of residue signs and handle the two small fields. |
| Section A<br>`sec:arithmetic` | `pair46` | [`Conjugates.turn_separation`](../../../PolygonDissection/Research/RowGraph/RationalTurns.lean#L76-L102)<br>[`Diagram.fifth_separates`](../../../PolygonDissection/Research/RowGraph/StandardDirections.lean#L40-L55) | The two square pairs need separation from every rational turn. Their proof uses the single residue 5. The general finite-conductor statement for differing signs is reused. |

## Lower bound and equality

| Article | Closure | Lean landmarks | Interpretation |
| --- | --- | --- | --- |
| Lemma 5.1<br>`lem:odd-rim` | `bound` | [`Diagram.saturated_even`](../../../PolygonDissection/Research/RowGraph/Account.lean#L72-L85)<br>[`odd_budget`](../../../PolygonDissection/Research/RowGraph/Weights.lean#L33-L44) | Lean tests a hypothetical total defect of one and uses saturation. The paper isolates a parity consequence for an odd rim. |
| Lemma 5.2<br>`lem:weight` | `bound` | [`coefficients`](../../../PolygonDissection/Research/RowGraph/Weights.lean#L46-L59)<br>[`mixed_cost`](../../../PolygonDissection/Research/RowGraph/Weights.lean#L98-L117)<br>[`pure_cost`](../../../PolygonDissection/Research/RowGraph/Weights.lean#L63-L96) | Real coefficients divide the excess of the common divisor over the sum of the two individual weights. |
| Eq. 5.1<br>`eq:defect` | `bound` | [`Diagram.component_lower`](../../../PolygonDissection/Research/RowGraph/Due.lean#L149-L168)<br>[`Diagram.decomposition`](../../../PolygonDissection/Research/RowGraph/Account.lean#L40-L53)<br>[`Diagram.combine`](../../../PolygonDissection/Research/RowGraph/Conditional.lean#L79-L113) | The paper gathers tree contributions first. Lean sums local defects and a row remainder. Both use the same Euler identity and total weight. |
| Lemma 5.3<br>`lem:separate` | `candidates` | [`Diagram.mixed_forces_cycle`](../../../PolygonDissection/Research/RowGraph/MixedBudget.lean#L129-L145)<br>[`Diagram.separate_vertices`](../../../PolygonDissection/Research/RowGraph/Separated.lean#L27-L57)<br>[`Diagram.separate_rows`](../../../PolygonDissection/Research/RowGraph/Separated.lean#L59-L94) | At equality in the strict gcd regime the vertex components and also the row components separate. |
| Eq. 5.2<br>`eq:contact-share` | `candidates` | [`Diagram.single_gap`](../../../PolygonDissection/Research/RowGraph/SingleGap.lean#L95-L105)<br>[`Diagram.joint_share`](../../../PolygonDissection/Research/RowGraph/JointShare.lean#L48-L83)<br>[`Diagram.joint_bound`](../../../PolygonDissection/Research/RowGraph/JointShare.lean#L85-L100) | Twice the local integer in the text is the gap in Lean. Exactly one component has nonzero gap. |
| Cor. 5.4<br>`cor:threepairs` | `candidates` | [`Diagram.strict_small`](../../../PolygonDissection/Research/RowGraph/Candidates.lean#L48-L52)<br>[`Diagram.three_candidates`](../../../PolygonDissection/Research/RowGraph/Candidates.lean#L54-L60)<br>[`regular_polygon_candidates`](../../../PolygonDissection/Research/RowGraph/Candidates.lean#L74-L78) | At most three pieces imply exactly three. The pentagon cases use the lower bound of two shared points. |

## Triangle and hexagon

| Article | Closure | Lean landmarks | Interpretation |
| --- | --- | --- | --- |
| Section 6<br>`sec:th` | `pair36` | [`Tiling.apex_assignment`](../../../PolygonDissection/Research/RowGraph/Apex.lean#L75-L89)<br>[`Tiling.three_splits`](../../../PolygonDissection/Research/RowGraph/Apex.lean#L135-L137)<br>[`Tiling.arm_contains`](../../../PolygonDissection/Research/RowGraph/FullSide.lean#L145-L158) | The triangle has one change on each open side. Pulling back a point on an arm shows the whole initial interval is present. |
| Lemma 6.1<br>`lem:diameter` | `pair36` | [`Hex.forced_diameter`](../../../PolygonDissection/Research/RowGraph/NoHalf.lean#L48-L62)<br>[`Hex.no_three`](../../../PolygonDissection/Research/RowGraph/NoHalf.lean#L64-L73)<br>[`Hex.no_diameter`](../../../PolygonDissection/Research/RowGraph/NoHalf.lean#L75-L77)<br>[`Hex.chain_shape`](../../../PolygonDissection/Research/RowGraph/DoubleSide.lean#L73-L114) | The fresh corner excludes a closed boundary on four hexagon vertices. A diameter forces a single piece on one half. |
| Lemma 6.2<br>`lem:interference` | `pair36` | [`Hex.unique_arrow`](../../../PolygonDissection/Research/RowGraph/UniquePair.lean#L70-L94)<br>[`Hex.unique_pair`](../../../PolygonDissection/Research/RowGraph/UniquePair.lean#L103-L108) | The two placements of the second arm are ruled out by occupied-side information. |
| Section 6<br>`sec:th` | `pair36` | [`Hex.complete_count`](../../../PolygonDissection/Research/RowGraph/HexSplits.lean#L29-L44)<br>[`Hex.count_pair`](../../../PolygonDissection/Research/RowGraph/HexSplits.lean#L47-L56)<br>[`Hex.rest_single`](../../../PolygonDissection/Research/RowGraph/HexSplits.lean#L58-L63) | Four complete sides are needed. The ownership count is two, one, one. |
| Section 6<br>`sec:th` | `pair36` | [`Hex.lower_splits`](../../../PolygonDissection/Research/RowGraph/HexSplits.lean#L65-L81)<br>[`Diagram.hex_budget`](../../../PolygonDissection/Research/RowGraph/HexBudget.lean#L60-L63)<br>[`Diagram.mark_count`](../../../PolygonDissection/Research/RowGraph/Ledger.lean#L83-L88)<br>[`Hex.split_counts`](../../../PolygonDissection/Research/RowGraph/HexSplits.lean#L83-L94)<br>[`Hex.saturated`](../../../PolygonDissection/Research/RowGraph/UnitArm.lean#L28-L32) | There are three triangle and two hexagon marks, none internal. This is the diameter and adjacency route. |
| Lemma 6.3<br>`lem:transfers` | `pair36` | [`Diagram.transfer_bound`](../../../PolygonDissection/Research/RowGraph/TransferBound.lean#L15-L55)<br>[`Hex.unit_mixed`](../../../PolygonDissection/Research/RowGraph/UnitArm.lean#L40-L70)<br>[`Hex.full_transfers`](../../../PolygonDissection/Research/RowGraph/MixedCorners.lean#L48-L95) | Counting eligible intervals forces two transfers. At equality all their ends are in the mixed trees. |
| Prop. 6.4<br>`prop:th` | `pair36` | [`Hex.tied_seam`](../../../PolygonDissection/Research/RowGraph/TriangleHexagon.lean#L31-L79)<br>[`Hex.few_corners`](../../../PolygonDissection/Research/RowGraph/TriangleHexagon.lean#L82-L95)<br>[`Hex.triangle_impossible`](../../../PolygonDissection/Research/RowGraph/TriangleHexagon.lean#L97-L144)<br>[`no_triangle_hexagon`](../../../PolygonDissection/Research/RowGraph/TriangleHexagon.lean#L152-L161) | The remaining split side pairs with itself. Three distinct sides cannot use just three hexagon corners. |

## Relative directions and the two square pairs

| Article | Closure | Lean landmarks | Interpretation |
| --- | --- | --- | --- |
| Lemma 7.1<br>`lem:square-tree` | `regularTS` | [`Diagram.right_angle_count`](../../../PolygonDissection/Research/RowGraph/PureTrees.lean#L139-L154)<br>[`Diagram.square_path`](../../../PolygonDissection/Research/RowGraph/PureTrees.lean#L167-L170)<br>[`Diagram.square_tree`](../../../PolygonDissection/Research/RowGraph/TreeReturns.lean#L106-L113) | The general count has a correction for degree four, which vanishes at three owners. |
| Lemma 7.2<br>`lem:rim-sign` | `regularTS` | [`return_sign`](../../../PolygonDissection/Research/RowGraph/OrbitSign.lean#L85-L98)<br>[`Diagram.return_orbits`](../../../PolygonDissection/Research/RowGraph/RimSign.lean#L37-L87)<br>[`Diagram.rim_sign`](../../../PolygonDissection/Research/RowGraph/RimSign.lean#L90-L93) | Equality of the corner classes for the missing arrow follows by counting. The arrow itself need not exist. |
| Prop. 7.3<br>`prop:direction` | `regularTS` | [`PairPeriod.transport`](../../../PolygonDissection/Research/RowGraph/PairInvariant.lean#L9-L35)<br>[`partner_invariant`](../../../PolygonDissection/Research/RowGraph/PairInvariant.lean#L37-L45)<br>[`Diagram.through_passage`](../../../PolygonDissection/Research/RowGraph/Passage.lean#L67-L89) | Actual motion order and endpoint reversal are retained. A same-type match can also be read at nonterminal ends of exposed intervals. |
| Prop. 7.3<br>`prop:direction` | `regularTS` | [`Diagram.three_axes`](../../../PolygonDissection/Research/RowGraph/DirectionBlocks.lean#L26-L43)<br>[`Diagram.phase_rotation`](../../../PolygonDissection/Research/RowGraph/DirectionBlocks.lean#L54-L60)<br>[`Diagram.mixed_axes`](../../../PolygonDissection/Research/RowGraph/DirectionBlocks.lean#L95-L101)<br>[`Diagram.rooted_blocks`](../../../PolygonDissection/Research/RowGraph/DirectionBlocks.lean#L103-L123) | The two-state implementation below replaces the word normal form. It requires a component meeting both rims. |
| Prop. 7.3<br>`prop:direction` | `regularTS` | [`Diagram.rational_of_passage`](../../../PolygonDissection/Research/RowGraph/DirectionBlocks.lean#L127-L147)<br>[`Diagram.return_obstruction`](../../../PolygonDissection/Research/RowGraph/DirectionArea.lean#L29-L39) | The period test and the common phase force directions over the turn field. That contradicts the area test. |
| Lemma 8.1<br>`lem:width` | `pair46` | [`SquareHex.projection_identity`](../../../PolygonDissection/Research/RowGraph/Triad.lean#L34-L46)<br>[`SquareHex.equilateral_width`](../../../PolygonDissection/Research/RowGraph/Triad.lean#L68-L74)<br>[`SquareHex.four_gap`](../../../PolygonDissection/Research/RowGraph/Triad.lean#L124-L143) | A polynomial projection identity replaces the angle estimate in the paper. |
| Lemma 8.2<br>`lem:five` | `pair46` | [`SquareHex.no_two_sides`](../../../PolygonDissection/Research/RowGraph/HalfArcs.lean#L105-L115)<br>[`SquareHex.two_cut_shape`](../../../PolygonDissection/Research/RowGraph/ArcOwners.lean#L74-L93)<br>[`SquareHex.opposite_contacts`](../../../PolygonDissection/Research/RowGraph/ArcOwners.lean#L121-L132) | When both hosts have two changes, choose a common owner and two opposite hexagon supports. |
| Eq. 8.2<br>`eq:sh-contacts` | `pair46` | [`Diagram.allowance_total`](../../../PolygonDissection/Research/RowGraph/SquareBudget.lean#L61-L69)<br>[`Diagram.no_pure_excess`](../../../PolygonDissection/Research/RowGraph/ContactBudget.lean#L73-L97)<br>[`Diagram.mixed_spent`](../../../PolygonDissection/Research/RowGraph/ContactBudget.lean#L99-L108) | An integer allowance of two controls the locations of the changes. |
| Lemma 8.3<br>`lem:sh-separated` | `pair46` | [`SquareHex.unmarked_length`](../../../PolygonDissection/Research/RowGraph/UnitBranches.lean#L24-L43)<br>[`Diagram.hex_branch`](../../../PolygonDissection/Research/RowGraph/PureTrees.lean#L40-L67)<br>[`SquareHex.separated_impossible`](../../../PolygonDissection/Research/RowGraph/HexFan.lean#L35-L59) | Separation gives an unmarked tree. Three unit arms at its branch cannot fit. |
| Lemma 8.4<br>`lem:sh-linked` | `pair46` | [`Diagram.pair_count`](../../../PolygonDissection/Research/RowGraph/SquareBudget.lean#L51-L52)<br>[`Diagram.linked_budget`](../../../PolygonDissection/Research/RowGraph/LinkedBudget.lean#L45-L79)<br>[`Diagram.linked_shape`](../../../PolygonDissection/Research/RowGraph/LinkedBudget.lean#L81-L92) | The odd returns and the unused circuit count give the tight linked component. |
| Prop. 8.5<br>`prop:sh` | `pair46` | [`SquareHex.witnesses`](../../../PolygonDissection/Research/RowGraph/ConnectedHex.lean#L26-L41)<br>[`Diagram.direction_obstruction`](../../../PolygonDissection/Research/RowGraph/DirectionArea.lean#L41-L51)<br>[`SquareHex.square_impossible`](../../../PolygonDissection/Research/RowGraph/SquareHexagon.lean#L29-L37)<br>[`no_square_hexagon`](../../../PolygonDissection/Research/RowGraph/SquareHexagon.lean#L41-L50) | The unmatched arrow on six sides forces a same-type match. The test uses both starts. |
| Eq. 9.1<br>`eq:ts-angles` | `regularTS` | [`Diagram.split_of_diameter`](../../../PolygonDissection/Research/RowGraph/TriangleSquare.lean#L17-L31)<br>[`Diagram.split_budget`](../../../PolygonDissection/Research/RowGraph/TriangleSquare.lean#L33-L38)<br>[`Diagram.triangle_cluster`](../../../PolygonDissection/Research/RowGraph/TriangleAccount.lean#L23-L41)<br>[`Diagram.branch_marks`](../../../PolygonDissection/Research/RowGraph/TriangleAccount.lean#L109-L132) | The diameter forces every triangle side to split. The three tips lie together and square corners occur in pairs. |
| Lemma 9.1<br>`lem:ts-tight` | `regularTS` | [`Diagram.branch_bound`](../../../PolygonDissection/Research/RowGraph/TriangleAccount.lean#L90-L92)<br>[`Wiring.left_account`](../../../PolygonDissection/Research/RowGraph/ShoreAccount.lean#L50-L81)<br>[`Diagram.triangle_tight`](../../../PolygonDissection/Research/RowGraph/TriangleEquality.lean#L37-L59) | Subtract one mark per triangle side and retain the even remainder. |
| Lemma 9.2<br>`lem:ts-odd` | `regularTS` | [`Diagram.triangle_mixes`](../../../PolygonDissection/Research/RowGraph/TriangleMix.lean#L121-L132)<br>[`Diagram.left_loop`](../../../PolygonDissection/Research/RowGraph/TriangleMix.lean#L134-L162)<br>[`Diagram.branch_parity`](../../../PolygonDissection/Research/RowGraph/TriangleAccount.lean#L135-L151)<br>[`Diagram.triangle_equality`](../../../PolygonDissection/Research/RowGraph/TriangleEquality.lean#L74-L90) | The two cases for v+p give the odd circuit in a component missing the square rim. |
| Prop. 9.3<br>`prop:ts` | `regularTS` | [`Wiring.closed_iff_unexposed`](../../../PolygonDissection/Research/RowGraph/OneSeam.lean#L28-L53)<br>[`Wiring.right_singleton`](../../../PolygonDissection/Research/RowGraph/OneSeam.lean#L150-L188)<br>[`Diagram.third_return`](../../../PolygonDissection/Research/RowGraph/TriangleTurn.lean#L39-L75) | Exposure gives a singleton row. A nontrivial remaining return would complete a transposition. |
| Prop. 9.3<br>`prop:ts` | `regularTS` | [`Wiring.direct_return`](../../../PolygonDissection/Research/RowGraph/SameGap.lean#L76-L101)<br>[`Wiring.double_cross`](../../../PolygonDissection/Research/RowGraph/DoubleCross.lean#L71-L102)<br>[`Diagram.same_order`](../../../PolygonDissection/Research/RowGraph/TriangleRim.lean#L64-L93) | One fixed square row bounds the triangle self-returns. The last alternative would use both ends at two square corners. |
| Prop. 9.3<br>`prop:ts` | `regularTS` | [`Diagram.square_triangle`](../../../PolygonDissection/Research/RowGraph/TriangleSquare.lean#L41-L62)<br>[`triangle_square`](../../../PolygonDissection/Research/RowGraph/TriangleSquare.lean#L66-L85)<br>[`triangle_square_bound`](../../../PolygonDissection/Research/RegularDissection.lean#L21-L25) | The actual triangle–square proof does not need the general candidate reduction. The six release comparisons specialize the same core. |

## Piece conventions

| Article | Closure | Lean landmarks | Interpretation |
| --- | --- | --- | --- |
| Lemma 10.1<br>`lem:fill` | `interior` | [`Filling.Envelope.connected`](../../../PolygonDissection/Research/Filling/Frontier.lean#L71-L75)<br>[`Filling.circuit_boundary`](../../../PolygonDissection/Research/Filling/Circuit.lean#L45-L76)<br>[`Filling.Envelope.simple`](../../../PolygonDissection/Research/Filling/Frontier.lean#L77-L84) | A generic trace gives connected interior after filling. A cycle with both complementary domains connected exhausts the boundary. |
| Prop. 10.2<br>`prop:fill` | `interior` | [`Filling.Partition.layer`](../../../PolygonDissection/Research/Filling/Layer.lean#L39-L77)<br>[`Filling.Partition.simple_outer`](../../../PolygonDissection/Research/Filling/Layer.lean#L79-L95)<br>[`Filling.Layer.match_outer`](../../../PolygonDissection/Research/Filling/Coarsen.lean#L25-L38) | The layer inside a proper fill is recovered up to congruence. Its label need not be fixed. |
| Prop. 10.2<br>`prop:fill` | `interior` | [`Filling.coarsen`](../../../PolygonDissection/Research/Filling/Coarsen.lean#L66-L105)<br>[`Filling.at_most_iff`](../../../PolygonDissection/Research/Filling/Coarsen.lean#L107-L117) | Any two simple polygonal hosts and any upper bound at most three. This reduction is independent of regularity. |
| Thm. 1.3<br>`thm:ae` | `all` | [`Filling.components_finite`](../../../PolygonDissection/Research/Filling/Components.lean#L75-L84)<br>[`Filling.closure_piece`](../../../PolygonDissection/Research/Filling/Components.lean#L96-L102)<br>[`Filling.atomize`](../../../PolygonDissection/Research/Filling/Atomize.lean#L115-L123) | The closures use the components of the first placement and their given isometries. |
| Thm. 1.3<br>`thm:ae` | `essential` | [`Filling.SegmentCover.ae_core`](../../../PolygonDissection/Research/Filling/Essential.lean#L20-L25)<br>[`Filling.atomize_ae`](../../../PolygonDissection/Research/Filling/Atomize.lean#L125-L142)<br>[`Filling.atomize_core`](../../../PolygonDissection/Research/Filling/Essential.lean#L78-L94) | Lean normalizes the labels, then uses dense agreement and the impossibility of an open null overlap. |
| Section 11<br>`sec:lean` | `common6` | [`TriangleSquare.Simple.normalized`](../../../PolygonDissection/Research/TriangleSquare.lean#L17-L20)<br>[`TriangleSquare.InteriorConnected.normalized`](../../../PolygonDissection/Research/TriangleSquare.lean#L39-L41) | See the comparison log for all six names. The two additional placement theorems drop the equal-area assumption. |

## Two choices of statements

For a closer check on the writing, [measure-article.sh](measure-article.sh)
takes the four claims in [Statements.lean](Statements.lean) and the
minimum theorem. They reach **3,876** declarations defined in 308 PD
modules. Of these, 3,869 also occur in the audit of 34 statements.
The 377 PD imports are identical. The measurement excludes the four
new client declarations from the PD count. The client module itself
is the one extra entry in `article.imports`.

**What changes in the map.** Of the 212 links in the numbered tables
above, 206 occur in the proofs or statements of these five targets.
The other six are two coordinate versions (`RegularHull.no_three`,
`RegularHull.no_three_interior`), two consequences for label counts
(`regular_polygon_four_of_preconnected`, `regular_polygon_four_ae`)
and two normalized triangle–square statements from the comparison.
The following seven declarations account for the whole difference
in the other direction. The first one recovers a statement about
the supplied sets. The last six justify the characterization of the
least component count at the end of Section 10.

| Additional PD declaration | Purpose |
| --- | --- |
| [`regular_tiling_contacts`](../../../PolygonDissection/Research/RowGraph/Equality.lean#L53-L62) | Count joint points in the two actual tilings. |
| [`Filling.iUnion_region`](../../../PolygonDissection/Research/Filling/Components.lean#L50-L51) | Recover a set from its components. |
| [`Filling.components_anti`](../../../PolygonDissection/Research/Filling/Components.lean#L86-L94) | Compare the counts for nested sets under a density condition. |
| [`Filling.regular_eq_of_ae`](../../../PolygonDissection/Research/Filling/Essential.lean#L27-L37) | Upgrade almost-everywhere equality of regular closed sets. |
| [`Filling.SegmentCover.same_core`](../../../PolygonDissection/Research/Filling/Essential.lean#L39-L43) | Characterize equality of cores by equality almost everywhere. |
| [`Filling.SegmentCover.core_le`](../../../PolygonDissection/Research/Filling/Essential.lean#L45-L49) | Taking a core cannot increase the count. |
| [`Filling.SegmentCover.minimal`](../../../PolygonDissection/Research/Filling/Essential.lean#L51-L60) | The minimum is attained by the core. |

## Following a proof term

The [path table](value-paths.tsv.gz) gives a second way to use this
map. It has one row per reachable pair of a starting statement and
a linked declaration. Each arrow goes from a declaration to a constant
appearing in its **value**, usually a proof term. A starting statement
can be its own target, in zero steps. A declaration can occur along
several routes. We report one shortest route, with all intermediate
names including private lemmas. An occurrence establishes a syntactic
dependency. It does not imply that the lemma is mathematically
indispensable.

For instance, the following two paths start at the same conclusion.
The first reaches the count of split sides. The second reaches the
projected-area argument for a fresh corner on each piece. Names are
abbreviated here as in the tables above.

```text
no_triangle_hexagon → Hex.triangle_impossible → Hex.palette
    → Hex.split_counts → Hex.lower_splits → Hex.count_pair

no_triangle_hexagon → Hex.triangle_impossible → Hex.full_transfers
    → Hex.unit_mixed → Hex.pair_shape → Hex.chain_shape → Hex.no_four
    → Diagram.new_corner_six → Diagram.hexagon_fresh
    → Diagram.three_with_new_corner → Diagram.three_exceptional
```

Two more paths locate the physical contacts and the reduction of
almost-everywhere covers.

```text
RegularPolygonPaper.many → regular_tiling_contacts → Diagram.exterior_contacts

RegularPolygonPaper.ae_components → regular_components_ae → Filling.atomize_core
    → Filling.atomize_ae → Filling.atomize_dense → Filling.closure_piece
```

| Starting statement in the article | PD declarations reached by types and values | Linked declarations reached by values |
| --- | ---: | ---: |
| `three` | 3,820 | 196 |
| `many` | 2,517 | 93 |
| `exact_components` | 3,842 | 198 |
| `ae_components` | 3,848 | 200 |
| `SegmentCover.minimal` | 29 | 10 |
| Union | 3,876 | 213 |

For all 39 starting statements, allowing edges from types and from
inductive types to their constructors recovers exactly the same
**linked targets** as following values alone. This agreement is specific to the linked declarations. The middle
column counts all reached PD declarations, including the dependencies
of types and the constructors of inductive types. It excludes the
article's own declarations. The [reproduction instructions](../../../REPRODUCING.md)
give a query on the compressed table and a check against the Lean environment.

## Details that affect the correspondence

**The paper statements.** The 34 roots include `Regular.bound` and
reach `Diagram.exterior_contacts` through the candidate calculation.
The library also provides
`regular_tiling_contacts`.
This convenient wrapper constructs the diagram from the supplied
tilings and belongs to a different term closure. The proof of
[`RegularPolygonPaper.many`](Statements.lean#L23-L59) builds the
tilings on the actual two indexed families before calling the wrapper.
The square conclusion is an additional calculation in the client.
For $n$ congruent to 1 modulo four, equality would allow only one
boundary change in the square. In the other residue classes
divisibility already excludes equality. This calculation adds no
new PD dependencies to the five measured statements.
The [separate export](external-checks.md) of the four paper statements
and the minimum theorem checks precisely these [types](article-types.txt).

**Endpoint paths and row signs.** A true edge has two endpoint occurrences.
The actual path pairs its ends by one common endpoint permutation.
A whole pair is internal to a placement, whereas an edge of the row graph
is an entire alternating equivalence between two free intervals. A crossing
uses one terminal on each rim. One interval pair can account for two endpoint
matches. Lean's `crossings` counts half the number of crossing paths.
For a connected row component the paper writes the nonnegative cycle rank
as a separate variable. Substituting the incident-degree identity into
`Wiring.minimum_cost` gives precisely the comparison with the closed
circuit count and the additional unit for a linked component without
crossings. The signed linear equations appear inside the proof of
`Wiring.pinned_bound`. In Lemma 3.1 the paper identifies the fixed
rows and computes the dimension of the cycle space by a spanning tree.
In Lean the vectors of the selected walks are columns of the endpoint
incidence map. They are orthogonal to cuts obtained from vertex labels
vanishing on the fixed rows. These are exactly the labels on the quotient
with value zero at the identified vertex. The sign solution is used in
the proof of the parity and unfixed-gap conclusions. No classification of matchings or search certificate
is supplied to this theorem.

**Which direction hypothesis is needed.** In the text the relative
orthogonal group is generated by a rotation with multiplier *u* and
a reflection with coefficient *bc*. Lean instead reads the following
two values along actual endpoint paths, up to a power of *u*, using
a direction *z* pointing into an interval. The column changes according
to the endpoint order and the transport state.

| Placement | 0 | 1 |
| --- | --- | --- |
| Square | $c\overline z$ | $bz$ |
| Other | $z$ | $bc\overline z$ |

The odd circuit implies finite order for *u*. The same-type passage
fixes *bc* up to roots of unity. The linked component fixes the
remaining phase. The text chooses independent placements with a
horizontal side. Lean passes through standard positions. A fifth-power
automorphism separates the square from either the triangle or the hexagon.
For the uniform bound, `Conjugates.separation` only needs to produce
a separating field admitting the two turns. The elementary argument
in the appendix identifies the smallest such generated field and also
notes membership of the two exceptional ratios in the larger field.

**The triangle and hexagon.**
The fresh-corner implication comes from `Diagram.three_exceptional`
through `Diagram.three_with_new_corner`, `Diagram.hexagon_fresh` and
`Diagram.new_corner_six`. The intermediate `Diagram.hexagon_fresh`
requires only that the other side count differ from six. It gives at
least three owners with a new corner, which means every owner at three
pieces. The last wrapper takes the more specific ordering used for the
triangle. The split count comes from the diameter and
adjacency tests, uniqueness of the double owner, the budget and the
count of marks. In particular `Hex.split_counts` uses
`Hex.lower_splits`, `Diagram.hex_budget` and `Diagram.mark_count`.
The lower split estimate in turn uses `Hex.complete_count`,
`Hex.count_pair` and `Hex.rest_single`. The text only requires
at least one new corner per piece. It never charges two
off-grid angles to the mark count. The triangle–hexagon proof does
not need the signed rank inequality of Section 3.

**Connected interiors.** The regular-closed argument in the text
proves exact coverage of the cores immediately. In the formal proof
`atomize_core` uses `atomize_ae` and then `atomize_dense`.
In particular the auxiliary theorem `Filling.regular_eq_of_ae`
used to characterize the representative is outside the 34-root
closure. So is
`Filling.SegmentCover.minimal`.
Its axioms are checked by the client and its term by the separate export. The slit example has
a [separate test](../three-piece/Tests.lean#L43-L141).
The four-piece coordinates, figures and worked graph counts are
ordinary examples. Neither an existence classification at four pieces
nor a general piece count after subtracting the number of holes is
part of the formal results cited here.
