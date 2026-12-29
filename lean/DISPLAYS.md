# Tagged formulas and tables

This index follows the 104-page English manuscript. It links the 110 formula tags and the 25 tables to the relevant definitions and proofs. The table index gives the printed number followed by the source label. For example, 15 (C3) is the table whose LaTeX label is `tab:C3`. The appendix tags in parentheses in the text are formula numbers. For the 23 numbered mathematical statements, see [MANUSCRIPT.md](MANUSCRIPT.md). All Lean names omit the leading namespace `Leech24`.

A link points to a result, an ingredient or the data to which a check applies. In several cases Lean proves the needed conclusion by a different argument. The audit prints the type of every linked declaration. Correspondence with the prose still requires reading the statements, especially the hypotheses.

## Clarifications incorporated in the 23 December manuscript

### The positive part following (14), p. 10

The argument of the positive part is Z₀/(4s) + Y/2 − 1 − s(3X/4 + 2D_z). It decreases for Z₀ ≥ 0. For a negative lower bound the argument can increase, but remains negative since Y < 2. In both cases the positive part is nonincreasing. The endpoint proof takes Z₀ = Z ≥ 0. The monotonicity proof in [FrameMonotone.lean](Leech24/FrameMonotone.lean) includes both cases.

### Table 15 (C3), p. 54

The revised caption reads “Minimal vectors at a prescribed inner product and design strengths of the projected sections.” The count refers to vectors in a signed section. With inner product zero there are 93,150 vectors, hence 46,575 antipodal pairs. With inner product 1 or 3 the opposite vector lies in the section with the negative inner product. The positive sections contain 48,600 and 4,050 vectors. The numerical entries and the proof are unchanged.

In [TableC3.lean](Leech24/TableC3.lean), the count is taken before projection and again after projection and normalization. In every orthonormal coordinate system on the complement, integration of a real polynomial on the unit sphere agrees with the finite average through the stated degree.

## Main text

| Label | Content | Lean declarations |
|:---|:---|:---|
| 1 | Parity mass in any intermediate lattice. The summand vanishes at the origin. | [`equation1`](Leech24/Weight.lean#L59) |
| 2 | Reciprocal covolume and radial mass. The lower bound for the edge sum is strict. The upper density bound is stronger here. | [`Tiling.equation2`](Leech24/Equation2.lean#L23)<br>[`Radial.density_range`](Leech24/VerifiedDensity.lean#L20)<br>[`Tiling.bound`](Leech24/Equation2.lean#L36) |
| 3 | Depth of the switched class | [`Switch.Quad.switching_depth`](Leech24/Switching.lean#L84) |
| 4 | Opposite sign patterns on a triangle. The proof works with the four possible values of the signed sum. It further estimates the individual edges in the overlap argument. | [`Switch.Quad.equation4`](Leech24/SwitchIdentities.lean#L15)<br>[`Switch.Quad.Tri.match_rows`](Leech24/TriangleSigns.lean#L26)<br>[`Switch.Quad.triangle`](Leech24/TriangleSigns.lean#L86) |
| 5 | Compatibility on a common edge. The first statement isolates the arithmetic step for one shared edge. | [`Switch.Quad.equation5`](Leech24/SwitchIdentities.lean#L22)<br>[`Switch.Quad.overlap`](Leech24/Overlap.lean#L33) |
| 6 | Sum of the six cross terms. The aligned cross terms are negative. | [`Switch.Quad.overlap`](Leech24/Overlap.lean#L33)<br>[`Switch.Quad.negative_and_positive`](Leech24/Overlap.lean#L68) |
| 7 | Reverse multiplicity and total quota | [`Switch.Quad.reverse_multiplicity`](Leech24/Multiplicity.lean#L36)<br>[`Switch.equation7`](Leech24/Equation7.lean#L73) |
| 8 | Transfer of class weights. The first entry checks the transfer inequality. The second sums it over the lattice. | [`Radial.Transfer.at_nonneg`](Leech24/TransferTest.lean#L47)<br>[`Switch.equation8`](Leech24/Equation8.lean#L78) |
| 9 | Laguerre transform and Poisson summation | [`Laguerre.equation9`](Leech24/Equation9.lean#L51) |
| 10 | Radial correction. The summation lemma gives the correction with the origin removed. | [`Radial.Plan.cost`](Leech24/RadialPlan.lean#L49)<br>[`Radial.Plan.total`](Leech24/CorrectionSum.lean#L52)<br>[`Radial.table1`](Leech24/DensityConclusion.lean#L95) |
| 11 | Smallest deviation | [`Extraction.DensityData.frame`](Leech24/RadialGap.lean#L56)<br>[`Extraction.shell_gap`](Leech24/RadialGap.lean#L16) |
| 12 | Frame entries and lower spectral bound | [`Extraction.Prepared.equation12`](Leech24/FrameEquations.lean#L15) |
| 13 | Sum of squares after subtracting the smallest deviation. The first estimate uses the active columns at a single vertex, before exclusion of an extra line. | [`Extraction.active_equation13`](Leech24/VertexColumns.lean#L15)<br>[`Extraction.Columns.active_square`](Leech24/VertexColumns.lean#L54)<br>[`Extraction.Prepared.equation13`](Leech24/FrameEquations.lean#L21) |
| 14 | Exclusion of an additional line. The endpoint argument applies to the positive part for any lower bound. The last entry is a second proof with a single nonnegative test parameter. | [`Extraction.extra_lower`](Leech24/ExtraColumn.lean#L50)<br>[`Extraction.extra_upper`](Leech24/ExtraColumn.lean#L41)<br>[`Extraction.equation14`](Leech24/FrameCompletion.lean#L34)<br>[`Extraction.Columns.frame_equation14`](Leech24/FrameEndpoint.lean#L32)<br>[`Extraction.monotone14`](Leech24/FrameMonotone.lean#L49)<br>[`Extraction.endpoint14`](Leech24/FrameEndpoint.lean#L15)<br>[`Extraction.Columns.endpoint_exclusion`](Leech24/FrameEndpoint.lean#L46)<br>[`Extraction.Columns.no_extra`](Leech24/ExtraColumn.lean#L72) |
| 15 | Support points for every sign vector | [`Extraction.Prepared.equation15`](Leech24/FrameEquations.lean#L31) |
| 16 | Price sum | [`Extraction.Prepared.equation16`](Leech24/SignAverage.lean#L41) |
| 17 | Trace and Frobenius estimates | [`Extraction.Prepared.trace_min`](Leech24/FrameTrace.lean#L27)<br>[`Extraction.Prepared.trace_max`](Leech24/FrameTrace.lean#L66)<br>[`Extraction.Prepared.frob`](Leech24/GramTrace.lean#L37) |
| 18 | Strict centered and uncentered bounds. The spectral part is given as two quadratic-form inequalities for all real vectors. | [`Extraction.Prepared.equation18`](Leech24/FrameEquations.lean#L45) |
| 19 | Order of the finite quotient | [`Extraction.Decomposition.index_range`](Leech24/FrameIndex.lean#L52) |
| 20 | Possible index parameters below twenty. Evenness suffices for the finite check. The final theorem excludes the whole range. | [`Projection.card_data`](Leech24/LatticeBound.lean#L51)<br>[`Table.covers_every_parameter`](Leech24/Table.lean#L52)<br>[`Extraction.index_parameter`](Leech24/IndexParameter.lean#L15) |
| 21 | Poisson sum with phase | [`Representatives.equation21`](Leech24/FirstIdentity.lean#L115) |
| 22 | Bound from the two-torsion subgroup | [`Representatives.equation22`](Leech24/Torsion.lean#L102)<br>[`lattice_torsion_bound`](Leech24/LatticeBound.lean#L90) |
| 23 | Intermediate lattice and its mass | [`Intermediate.choose`](Leech24/Equation23.lean#L27)<br>[`Intermediate.Choice.equation23`](Leech24/Equation23.lean#L46) |
| 24 | Comparison on the dual lattice | [`Intermediate.Choice.equation24`](Leech24/Equation24.lean#L23) |
| 25 | Comparison on the intermediate lattice | [`Intermediate.Choice.equation25`](Leech24/Equation25.lean#L31) |
| 26 | Clipped spectral factors | [`Intermediate.Choice.equation26`](Leech24/Equation26.lean#L20) |
| 27 | Short-vector count | [`Intermediate.Choice.equation27`](Leech24/Equation27.lean#L28) |
| 28 | Spectral sum | [`Radial.Spectrum.Valid.hasSum`](Leech24/SpectrumBounds.lean#L64)<br>[`Radial.Spectrum.Valid.upper`](Leech24/SpectrumBounds.lean#L72) |
| 29 | Auxiliary upper bound | [`Auxiliary.Source.equation29`](Leech24/Equation29.lean#L44) |
| 30 | Linear lower bound in reciprocal covolume | [`Radial.tangent`](Leech24/EdgeTangentBound.lean#L22)<br>[`Radial.Slope.bound`](Leech24/SlopeTable.lean#L29) |
| 31 | Lower certificate on the window and the two rays. The finite window and the ray estimates are checked separately. | [`Radial.WindowFit.point`](Leech24/WeightedPoint.lean#L32)<br>[`Cert.PairData.Good`](Leech24/PairRanges.lean#L23)<br>[`Cert.PairData.Strict`](Leech24/StrictPairs.lean#L21)<br>[`Cert.Lower0.strict_signs`](Leech24/StrictLower0.lean#L14) |
| 32 | Sum of the lower certificate. The tail has already been bounded in the first statement. | [`Radial.WindowFit.eq32`](Leech24/WeightedSum.lean#L44)<br>[`Radial.LowerData.conclusion`](Leech24/LowerCertificate.lean#L50) |
| 33 | Numerical tail test. The numerical inequality is the small field of LowerData. | [`Radial.Spectrum.Valid.tail_le`](Leech24/SpectrumBounds.lean#L49)<br>[`Radial.lower_data`](Leech24/LowerCertificate.lean#L38) |
| 34 | Global stability | [`Stability.theorem_B`](Leech24/GlobalStability.lean#L55)<br>[`Specification.theorem_B`](Leech24/SpecificationProof.lean#L40) |

## Appendix A

| Label | Content | Lean declarations |
|:---|:---|:---|
| A1 | Row identities and averages | [`Angle.Diagram.D_nonneg`](Leech24/Diagram.lean#L118)<br>[`Angle.Diagram.D_le`](Leech24/Diagram.lean#L120)<br>[`Angle.Diagram.H₂_le`](Leech24/Diagram.lean#L110)<br>[`Angle.Diagram.ea_δ`](Leech24/Diagram.lean#L125)<br>[`Angle.Diagram.δ_H`](Leech24/Diagram.lean#L132) |
| A2 | Vertex and edge cone integrals. Both formulas use the reference measure, absorbing the corresponding regular integral. | [`Dirichlet.v_formula`](Leech24/ConeRatios.lean#L50)<br>[`Dirichlet.e_formula`](Leech24/ConeRatios.lean#L57) |
| A3 | Vertex bound from the changed variables | [`Angle.Diagram.vertex_A3`](Leech24/VertexA3.lean#L43) |
| A4a | Unweighted logarithmic estimate | [`Angle.Diagram.vertex_A4a`](Leech24/VertexLog.lean#L17) |
| A4b | Weighted logarithmic estimate | [`Angle.Diagram.vertex_A4b`](Leech24/VertexLog.lean#L40) |
| A5 | One vertex with the off-diagonal contribution | [`Angle.Diagram.vertex_A5`](Leech24/VertexIdentity.lean#L33) |
| A6 | Tangent comparison on an edge | [`Angle.Diagram.edge_A6`](Leech24/EdgeTangent.lean#L63) |
| A7 | The local solid-angle estimate | [`Angle.Diagram.local_A7`](Leech24/LocalAngle.lean#L54) |

## Appendix B

| Label | Content | Lean declarations |
|:---|:---|:---|
| B1 | Classification of the finite extension | [`Frame.equation_B1`](Leech24/FiniteTheorem.lean#L25) |
| B0 | Restriction to a subset of one row | [`Frame.equation_B0`](Leech24/RowBound.lean#L25) |
| B0a | The two lift congruences | [`Frame.ExactGrid.criterion`](Leech24/LiftCriterion.lean#L47)<br>[`Frame.ExactGrid.onto_lifts`](Leech24/LiftCriterion.lean#L62) |
| B2 | Allowed inner products on a layer | [`Frame.equation_B2`](Leech24/LayerSeparation.lean#L55) |
| B3 | Capacity inequalities. The full count includes the zero word. The dual prices may replace a count by a proved lower bound. | [`Frame.OddData.capacity`](Leech24/LayerUnion.lean#L79)<br>[`Frame.OddData.rate`](Leech24/ActualRates.lean#L20)<br>[`Frame.profile_count`](Leech24/ProfileCount.lean#L19) |
| B4 | Entry bound for an arbitrary real vector | [`Frame.equation_B4`](Leech24/EntryBound.lean#L36)<br>[`Frame.stripe_upper`](Leech24/FrameSigns.lean#L63) |
| B5 | Averaging single-coordinate changes. The mean estimate is stated directly. The exclusion also has a proof from a coarser estimate. | [`Frame.equation_B5`](Leech24/EighthAverage.lean#L26)<br>[`Frame.corrected_mean`](Leech24/AxisCorrection.lean#L51) |
| B6 | Coefficient projection for the full lift count | [`Frame.ExactGrid.projected_count`](Leech24/LiftCounts.lean#L21)<br>[`Frame.ExactGrid.equation_B6`](Leech24/LiftCounts.lean#L34) |
| B7 | Three choices in each coordinate | [`Ternary.equation_B7`](Leech24/EquationB7.lean#L20)<br>[`Ternary.agreement`](Leech24/EquationB7.lean#L53) |
| B8 | Balance on all words of an effective code | [`Frame.effective_balance`](Leech24/EffectiveCode.lean#L39) |
| B9 | What the fixed-size character row measures. The first identity allows arbitrary real masses satisfying the balance condition. The last theorem specializes to the example. | [`Shortened.equation_B9`](Leech24/ConditionalRow.lean#L15)<br>[`Shortened.residual`](Leech24/OriginalBound.lean#L20)<br>[`Shortened.Example.equation_B9`](Leech24/FractionOptimum.lean#L74) |

## Appendix C

| Label | Content | Lean declarations |
|:---|:---|:---|
| C1 | Integral marks and their row sums | [`Hole.shell`](Leech24/Hole.lean#L53) |
| C2 | Strict displacement criterion | [`Cycles.cycle_shift`](Leech24/CycleMove.lean#L43)<br>[`Hole.displacement`](Leech24/Displacement.lean#L55) |
| C2a | Exterior distance, including the error term | [`Hole.exterior_identity`](Leech24/Displacement.lean#L76)<br>[`Hole.exterior_margin`](Leech24/Displacement.lean#L105) |
| C3 | Cycle duality and attainment | [`Cycles.Vertices.equation_C3`](Leech24/CycleStrong.lean#L81) |
| C4 | Lower estimates for the cycle cost. The certificates give a strict bound and, for positive mean, a feasible vector at strictly lower cost. | [`Cycles.Checked.large`](Leech24/CheckedForm.lean#L45)<br>[`Cycles.Checked.solution`](Leech24/CheckedForm.lean#L50)<br>[`Cycles.Checked.positive`](Leech24/CheckedForm.lean#L59) |
| C5 | Simultaneous displacements | [`Cycles.Checked.no_cover`](Leech24/CycleCriterion.lean#L26)<br>[`Cycles.Checked.barrier`](Leech24/CycleCriterion.lean#L44) |
| C6 | Moment coefficients | [`Symmetry.equation_C6`](Leech24/EquationC6.lean#L45) |
| C7 | Mean polynomial of a cycle charge. EightMeans.lean supplies all eight specializations. | [`Symmetry.equation_C7`](Leech24/EquationC7.lean#L37)<br>[`SpectrumGrid.mean_p7_3`](Leech24/EightMeans.lean#L16)<br>[`SpectrumGrid.mean_p9_18`](Leech24/EightMeans.lean#L65) |
| C8 | Endpoint and mass bounds for the normalized spectrum | [`Rigidity.caps_of`](Leech24/RankCaps.lean#L22)<br>[`Rigidity.caps.single`](Leech24/RankCaps.lean#L27)<br>[`Rigidity.caps.other`](Leech24/RankCaps.lean#L30)<br>[`Rigidity.caps.mass`](Leech24/SpectralParts.lean#L40) |
| C9 | Signed displacements in an eight-frame | [`Rigidity.EightBasis.signed`](Leech24/FrameDisplacement.lean#L54) |
| C10 | Largest eigenvalue in terms of the bottom direction | [`Rigidity.Bottom.eq_C10`](Leech24/ShapeStretch.lean#L68) |
| C11 | Lower bound for the cubic statistic. The statistic is multiplied by the variance so that division at zero is unnecessary. | [`Rigidity.Band.positive`](Leech24/SkewBand.lean#L59)<br>[`Rigidity.Band.eq_C11`](Leech24/SkewBand.lean#L63) |
| C12 | Cubic and quartic estimates | [`Rigidity.SectionBounds.cubic`](Leech24/SectionBounds.lean#L53)<br>[`Rigidity.SectionBounds.upper`](Leech24/SectionBounds.lean#L69)<br>[`Rigidity.SectionBounds.fourth`](Leech24/SectionBounds.lean#L78) |
| C13 | Trace and determinant after recognition | [`Packing.reduction`](Leech24/TraceReduction.lean#L24)<br>[`Rigidity.small_det`](Leech24/TraceCuts.lean#L26) |
| C14 | Simplified upper bound | [`Rigidity.Strain.c14`](Leech24/StretchCap.lean#L51) |
| C15 | Lower bound on the reciprocal scale | [`Rigidity.Strain.c15`](Leech24/StretchCap.lean#L55) |
| C16 | Upper envelope for a charge | [`Rigidity.Charge.c16`](Leech24/ChargeFormula.lean#L59)<br>[`Rigidity.Charge.lift_c16`](Leech24/ChargeFormula.lean#L76)<br>[`Rigidity.Strain.choice`](Leech24/ChargeChoice.lean#L42) |

## Appendix D

| Label | Content | Lean declarations |
|:---|:---|:---|
| D1 | Code enumerator | [`Frame.GoodCode.equation_D1`](Leech24/CodeCounts.lean#L45) |
| D2 | Leech lattice in coordinates | [`Frame.equation_D2`](Leech24/LeechModel.lean#L66)<br>[`Specification.leech_eq`](Leech24/SpecificationMetric.lean#L28) |
| D3 | First three shell sizes | [`Frame.Shell.equation_D3`](Leech24/ThreeShells.lean#L63) |
| D4 | The arithmetic identity for even monomials. The rational identity applies to every ordered composition of five. The design theorem uses directional moments and polarization. | [`Design.Monomial.equation_D4`](Leech24/EquationD4.lean#L69)<br>[`Design.spherical_11_design`](Leech24/DesignPolynomial.lean#L68) |
| D5 | Exterior shells given by marks | [`Intrusion.eq_D5`](Leech24/EquationD5.lean#L41) |

## Appendix E

| Label | Content | Lean declarations |
|:---|:---|:---|
| E1 | Isotropy of the root system | [`HarmonicTheta.root_moment`](Leech24/RootLaw.lean#L45) |
| E2 | Bound on the root height | [`Cover.Grading.height_upper`](Leech24/RootMoment.lean#L52)<br>[`Cover.Grading.cox_upper`](Leech24/RootMoment.lean#L60) |

## Appendix F

| Label | Content | Lean declarations |
|:---|:---|:---|
| F1 | Stability slopes and their endpoints | [`SpectrumGrid.equation_F1`](Leech24/EquationF1.lean#L56) |
| F2 | Allowance for a displaced center | [`Cycles.Checked.eq_F2`](Leech24/ShiftCriterion.lean#L24) |
| F3 | Reciprocal scale with an error term | [`Rigidity.Strain.eq_F3`](Leech24/FlexTable.lean#L59) |
| F4 | Largest eigenvalue with an error term | [`Rigidity.Bottom.eq_F4`](Leech24/ShapeStretch.lean#L30) |
| F5 | Simplex lower bound | [`Simplex.eq_F5`](Leech24/SimplexSlope.lean#L59)<br>[`SpectrumGrid.image_cover`](Leech24/EquationF1.lean#L21) |
| F6 | Strict local improvement | [`Simplex.eq_F6`](Leech24/LocalSlope.lean#L47) |
| F7 | The deformed circumradius | [`Simplex.eq_F7`](Leech24/SimplexCenter.lean#L32) |
| F8 | Moment in an explicit lattice direction | [`Simplex.eq_F8`](Leech24/SimplexAxis.lean#L56) |
| F9 | Sharp threshold for 25 sites. The Lean statement uses the square of the ratio. | [`ExteriorBounds.sharp25`](Leech24/SharpThresholds.lean#L90) |
| F10 | Distance to an exterior lattice point | [`ExteriorBounds.Family.equation_F10`](Leech24/ExteriorGap.lean#L29) |
| F11 | The equalizing center and component radii | [`ExteriorBounds.equation_F11`](Leech24/ExteriorIdentity.lean#L43) |
| F12 | Comparison with a weighted mean radius | [`ExteriorBounds.Family.equation_F12`](Leech24/ExteriorIdentity.lean#L73) |
| F13 | Norm on the first exterior shell | [`ExteriorBounds.Family.equation_F13`](Leech24/FirstNorm.lean#L43) |
| F14 | Comparison on every exterior shell | [`ExteriorBounds.Family.equation_F14`](Leech24/ExteriorInequality.lean#L27) |
| F15 | Perturbation of the center | [`ExteriorBounds.Family.equation_F15`](Leech24/ExteriorInequality.lean#L55) |
| F16 | One-axis deformation | [`Intrusion.one_axis`](Leech24/OneAxis.lean#L35)<br>[`Intrusion.OneAxis.eval`](Leech24/OneAxis.lean#L54)<br>[`Intrusion.OneAxis.self`](Leech24/OneAxis.lean#L72)<br>[`Intrusion.isolate`](Leech24/SingleTarget.lean#L20) |
| F17 | The selected point and every other point | [`Intrusion.OneAxis.eq_F17`](Leech24/IntrusionPacking.lean#L88) |

## Appendix G

| Label | Content | Lean declarations |
|:---|:---|:---|
| G1 | Uniform gap and equality | [`Stability.eq_G1`](Leech24/GlobalStability.lean#L30) |
| G2 | Frame of a class with small minimum deviation | [`Extraction.Flexible.eq_G2`](Leech24/MarkedFirstColumn.lean#L87) |
| G3 | Bounds for one side and both sides | [`Relaxed.eq_G3`](Leech24/FullHeight.lean#L17) |
| G4 | Modified radial sum | [`Lifted.weighted`](Leech24/LiftedWeight.lean#L24)<br>[`Lifted.edgeFactor`](Leech24/LiftedWeight.lean#L19)<br>[`Tiling.Near.equation_G4`](Leech24/EquationG4.lean#L23) |
| G5 | Column deviations in the relaxed geometry | [`Extraction.Flexible.Prepared.eq_G5`](Leech24/ColumnDeviation.lean#L67) |
| G6 | Moments of the relaxed frame | [`Extraction.Flexible.Prepared.eq_G6`](Leech24/FlexibleMoments.lean#L53)<br>[`Extraction.Flexible.Prepared.squares_le`](Leech24/FlexibleMoments.lean#L23) |
| G7 | Length intervals and the short set | [`Stability.eq_G7`](Leech24/Reconstruction.lean#L39) |
| G8 | Positive correction and recovery of the distance | [`Stability.eq_G8`](Leech24/Reconstruction.lean#L31) |

## Appendix H

| Label | Content | Lean declarations |
|:---|:---|:---|
| H1 | Decomposition of the vertex bound | [`Angle.Diagram.identity_H1`](Leech24/VertexIdentity.lean#L24) |
| H2 | The weighted off-diagonal term | [`Angle.Diagram.identity_H2`](Leech24/VertexIdentity.lean#L59)<br>[`StarTest.sign_test`](Leech24/StarMidpoint.lean#L46) |
| H3 | Signs before squaring | [`Angle.Bernstein.signs_H3`](Leech24/Signs.lean#L38) |
| H4 | Strengthened local inequality | [`Angle.Diagram.local_H4`](Leech24/LocalAngle.lean#L45) |
| H5 | Local estimate with nonnegative remainders | [`Angle.Diagram.identity_H5`](Leech24/AngleIdentity.lean#L44) |
| H6 | Equal class sums for general radial factors | [`Selection.equation_H6`](Leech24/EquationH6.lean#L49)<br>[`Selection.shared_total`](Leech24/EquationH6.lean#L64) |
| H7 | Two switch identities. The formulas use unscaled deviations. Setting the gap unit to one gives the displayed identities. | [`Switch.Quad.equation_H7`](Leech24/SwitchIdentities.lean#L35) |
| H8 | Clearing powers and denominators. The sign of the unsquared bound and positivity of the denominators are checked separately. | [`Radial.Edge.equation_H8`](Leech24/SquaredEdge.lean#L33)<br>[`Radial.Edge.old`](Leech24/SquaredEdge.lean#L17)<br>[`Radial.Edge.enlarged`](Leech24/SquaredEdge.lean#L20)<br>[`Radial.Edge.edge_square`](Leech24/EdgeSquareBound.lean#L22)<br>[`Radial.Edge.edge_limit`](Leech24/EdgeSquareBound.lean#L31) |

## Tables

| Label | Content | Lean declarations |
|:---|:---|:---|
| 1 (M1) | Seven bounds on reciprocal covolume. The whole table is combined in the first theorem. The strict sign checks cover both rays for each polynomial pair. | [`Radial.table1`](Leech24/DensityConclusion.lean#L95)<br>[`Cert.Density2.strict_signs`](Leech24/StrictDensity2.lean#L14)<br>[`Cert.Density8.strict_signs`](Leech24/StrictDensity8.lean#L14) |
| 2 (M2) | Trace and squared Frobenius bounds on the two subdivisions. The same upper endpoint 80 occurs in both subdivisions. At 30 the two entries have different precision. | [`Extraction.Prepared.cap_30_coarse`](Leech24/FrameCaps.lean#L58)<br>[`Extraction.Prepared.cap_45`](Leech24/FrameCaps.lean#L42)<br>[`Extraction.Prepared.cap_58`](Leech24/FrameCaps.lean#L50)<br>[`Extraction.Prepared.cap_80`](Leech24/FrameCaps.lean#L54)<br>[`Extraction.Prepared.cap_11`](Leech24/FrameCaps.lean#L26)<br>[`Extraction.Prepared.cap_19`](Leech24/FrameCaps.lean#L30)<br>[`Extraction.Prepared.cap_30`](Leech24/FrameCaps.lean#L34)<br>[`Extraction.Prepared.cap_42`](Leech24/FrameCaps.lean#L38)<br>[`Extraction.Prepared.cap_56`](Leech24/FrameCaps.lean#L46) |
| 3 (M3) | Auxiliary theta sums for indices 10 through 16 | [`Auxiliary.tab0`](Leech24/FirstSeed.lean#L22)<br>[`Auxiliary.tab1`](Leech24/AllSeeds.lean#L31)<br>[`Auxiliary.tab2`](Leech24/AllSeeds.lean#L36)<br>[`Auxiliary.tab3`](Leech24/AllSeeds.lean#L41)<br>[`Auxiliary.tab4`](Leech24/AllSeeds.lean#L46) |
| 4 (M4) | Auxiliary theta sums for index 18 | [`Auxiliary.tab5`](Leech24/AllSeeds.lean#L51)<br>[`Auxiliary.tab6`](Leech24/AllSeeds.lean#L56)<br>[`Auxiliary.tab7`](Leech24/AllSeeds.lean#L61)<br>[`Auxiliary.tab8`](Leech24/AllSeeds.lean#L66)<br>[`Auxiliary.tab9`](Leech24/AllSeeds.lean#L71)<br>[`Auxiliary.tab10`](Leech24/AllSeeds.lean#L76)<br>[`Auxiliary.tab11`](Leech24/AllSeeds.lean#L81)<br>[`Auxiliary.tab12`](Leech24/AllSeeds.lean#L86) |
| 5 (M5) | Three tangent parameters and the edge inequality | [`Radial.Slope.first`](Leech24/SlopeTable.lean#L21)<br>[`Radial.Slope.second`](Leech24/SlopeTable.lean#L22)<br>[`Radial.Slope.third`](Leech24/SlopeTable.lean#L23)<br>[`Radial.Slope.verified`](Leech24/SlopeTable.lean#L26)<br>[`Radial.Slope.bound`](Leech24/SlopeTable.lean#L29) |
| 6 (M6) | The fifteen comparisons of upper and lower bounds. The table stores endpoints in thousandths and bounds in units of 10⁻⁵. The smallest gap is 563 in these units. | [`Table.rows`](Leech24/Table.lean#L27)<br>[`Rows.Situation.rows`](Leech24/FullComparison.lean#L31)<br>[`Rows.comparison`](Leech24/FullComparison.lean#L51)<br>[`Table.all_gaps`](Leech24/Table.lean#L47)<br>[`Table.least_gap_attained`](Leech24/Table.lean#L49)<br>[`Table.gap_after_loss`](Leech24/Table.lean#L115) |
| 7 (B1) | Short supports for an element of order three. The zero word alone exceeds capacity for sizes 9 and 10. The seven other bounds use the first family of rows. | [`Shortened.first_zero`](Leech24/OriginalChecks.lean#L14)<br>[`Shortened.table_B1`](Leech24/OriginalBound.lean#L57)<br>[`Shortened.originalRow`](Leech24/OriginalRows.lean#L20) |
| 8 (B2) | Dimension and exterior size for order four | [`Frame.table_B2`](Leech24/TableB2.lean#L21)<br>[`Frame.maxDimension`](Leech24/TableB2.lean#L14)<br>[`Frame.maxExterior`](Leech24/ExteriorSyndrome.lean#L46) |
| 9 (B3) | Conditional bounds with the required total size. The shortened rows use the required size B. Keeping the offset in the residual inequality shows why substituting a free total X is invalid. | [`Shortened.table_B3`](Leech24/OriginalBound.lean#L64)<br>[`Shortened.residual`](Leech24/OriginalBound.lean#L20)<br>[`Shortened.originalRow`](Leech24/OriginalRows.lean#L20) |
| 10 (B4) | Comparison of full and restricted counts. The last result counts the 35,368 changes under the separate parity test of B.9.3. | [`Comparison.table_B4_inputs`](Leech24/ProfileSweep.lean#L92)<br>[`Comparison.undercount`](Leech24/StrictLayer.lean#L32)<br>[`Comparison.changed_count`](Leech24/RotationCount.lean#L64) |
| 11 (B5) | Shortened codes of unknown size. The rows bound the total for arbitrary feasible masses with a unit mass at the origin. They include the seven whole-code checks. | [`Shortened.table_B5`](Leech24/ShorteningBound.lean#L70) |
| 12 (B6) | Fractional example of effective length 15. The optimum is 48/5 for the displayed relaxation. Substituting B = 16 in the conditional expression gives 96. | [`Shortened.Example.full_columns`](Leech24/FractionColumns.lean#L17)<br>[`Shortened.Example.survivors`](Leech24/FractionColumns.lean#L43)<br>[`Shortened.Example.table_B6`](Leech24/FractionOptimum.lean#L67)<br>[`Shortened.Example.conditional_row`](Leech24/FractionOptimum.lean#L79) |
| 13 (C1) | Cycle polyhedron vertices and dihedral orbits | [`Cycles.Vertices.table_C1`](Leech24/TableC1.lean#L31) |
| 14 (C2) | A signed displacement and the first exterior shell | [`SignedWeights.table_C2`](Leech24/TableC2.lean#L21) |
| 15 (C3) | Signed section sizes and design strengths. The count is of minimal vectors with the specified signed inner product. See the caption correction above. | [`Sections.cut`](Leech24/SignedSection.lean#L16)<br>[`Sections.Row`](Leech24/TableC3.lean#L20)<br>[`Sections.IsDesign`](Leech24/SectionPolynomial.lean#L69)<br>[`Sections.project`](Leech24/SectionProject.lean#L33)<br>[`Sections.project_inj`](Leech24/SectionProject.lean#L38)<br>[`Sections.table_C3`](Leech24/TableC3.lean#L32) |
| 16 (C4) | Three affine estimates. Here T = 24μ. | [`Rigidity.Budget.table`](Leech24/StretchTable.lean#L44)<br>[`Rigidity.Mild.exact_table`](Leech24/ShapeStretch.lean#L37) |
| 17 (C5) | Two ranges for the charge bounds | [`Rigidity.range10`](Leech24/ChargeRanges.lean#L40)<br>[`Rigidity.range18`](Leech24/ChargeRanges.lean#L50)<br>[`Rigidity.range_top`](Leech24/ChargeRanges.lean#L60) |
| 18 (C6) | Four strict endpoint comparisons | [`Rigidity.charge10_ends`](Leech24/ChargeTests.lean#L39)<br>[`Rigidity.charge18_ends`](Leech24/ChargeTests.lean#L55)<br>[`Rigidity.Charge.Window.band`](Leech24/ChargeRanges.lean#L26) |
| 19 (D1) | Nearest neighbours and their cycle structure | [`Cycles.table_D1`](Leech24/NearestLists.lean#L69) |
| 20 (D2) | Seven shell counts for each deep hole | [`Counting.table_D2`](Leech24/TableD2.lean#L17)<br>[`Intrusion.eq_D5`](Leech24/EquationD5.lean#L41) |
| 21 (F1) | Sharp thresholds for minimum and maximum tests | [`ExteriorBounds.sharp7`](Leech24/SharpThresholds.lean#L78)<br>[`ExteriorBounds.sharp9`](Leech24/SharpThresholds.lean#L84)<br>[`ExteriorBounds.sharp25`](Leech24/SharpThresholds.lean#L90) |
| 22 (F2) | Constants in the uniform estimates | [`ExteriorBounds.constants7`](Leech24/ExteriorTable.lean#L52)<br>[`ExteriorBounds.constants9`](Leech24/ExteriorTable.lean#L62)<br>[`ExteriorBounds.constants25`](Leech24/ExteriorTable.lean#L72) |
| 23 (F3) | Deformations isolating a point on the second shell | [`Counting.table_F3`](Leech24/TableD2.lean#L20)<br>[`Intrusion.table7`](Leech24/TableF3.lean#L18)<br>[`Intrusion.table9`](Leech24/TableF3.lean#L23)<br>[`Intrusion.table25`](Leech24/TableF3.lean#L28)<br>[`Intrusion.isolate`](Leech24/SingleTarget.lean#L20) |
| 24 (H1) | Rounded Bernstein lower bounds | [`Angle.Bernstein.Plo_rounding`](Leech24/EdgeTable.lean#L31)<br>[`Angle.Bernstein.Qlo_rounding`](Leech24/EdgeTable.lean#L93)<br>[`Angle.Bernstein.Phi_rounding`](Leech24/EdgeTable.lean#L62)<br>[`Angle.Bernstein.Qhi_rounding`](Leech24/EdgeTable.lean#L124) |
| 25 (H2) | Two tests of the switching rule | [`SwitchTest.table_H2`](Leech24/GlueSwitch.lean#L66)<br>[`SwitchTest.unique_short`](Leech24/GlueExamples.lean#L18) |

## Strict inequalities for the polynomial pairs

Each link gives strict positivity of the dual polynomial on its ray and a strict bound on the primal polynomial on its tail. The threshold and the starting points are arguments of `Cert.PairData.Strict`. The auxiliary pairs have primal threshold −1. The others have threshold zero.

### Angle

- [`Cert.Angle.strict_signs`](Leech24/StrictAngle.lean#L14)

### Density

- [`Cert.Density2.strict_signs`](Leech24/StrictDensity2.lean#L14)
- [`Cert.Density3.strict_signs`](Leech24/StrictDensity3.lean#L14)
- [`Cert.Density4.strict_signs`](Leech24/StrictDensity4.lean#L14)
- [`Cert.Density5.strict_signs`](Leech24/StrictDensity5.lean#L14)
- [`Cert.Density6.strict_signs`](Leech24/StrictDensity6.lean#L14)
- [`Cert.Density7.strict_signs`](Leech24/StrictDensity7.lean#L14)
- [`Cert.Density8.strict_signs`](Leech24/StrictDensity8.lean#L14)

### Auxiliary theta sums

- [`Cert.Theta0.strict_signs`](Leech24/StrictTheta0.lean#L14)
- [`Cert.Theta1.strict_signs`](Leech24/StrictTheta1.lean#L14)
- [`Cert.Theta2.strict_signs`](Leech24/StrictTheta2.lean#L14)
- [`Cert.Theta3.strict_signs`](Leech24/StrictTheta3.lean#L14)
- [`Cert.Theta4.strict_signs`](Leech24/StrictTheta4.lean#L14)
- [`Cert.Theta5.strict_signs`](Leech24/StrictTheta5.lean#L14)
- [`Cert.Theta6.strict_signs`](Leech24/StrictTheta6.lean#L14)
- [`Cert.Theta7.strict_signs`](Leech24/StrictTheta7.lean#L14)
- [`Cert.Theta8.strict_signs`](Leech24/StrictTheta8.lean#L14)
- [`Cert.Theta9.strict_signs`](Leech24/StrictTheta9.lean#L14)
- [`Cert.Theta10.strict_signs`](Leech24/StrictTheta10.lean#L14)
- [`Cert.Theta11.strict_signs`](Leech24/StrictTheta11.lean#L14)
- [`Cert.Theta12.strict_signs`](Leech24/StrictTheta12.lean#L14)

### Lower bounds

- [`Cert.Lower0.strict_signs`](Leech24/StrictLower0.lean#L14)
- [`Cert.Lower1.strict_signs`](Leech24/StrictLower1.lean#L14)
- [`Cert.Lower2.strict_signs`](Leech24/StrictLower2.lean#L14)
- [`Cert.Lower3.strict_signs`](Leech24/StrictLower3.lean#L14)
- [`Cert.Lower4.strict_signs`](Leech24/StrictLower4.lean#L14)
- [`Cert.Lower5.strict_signs`](Leech24/StrictLower5.lean#L14)
- [`Cert.Lower6.strict_signs`](Leech24/StrictLower6.lean#L14)
- [`Cert.Lower7.strict_signs`](Leech24/StrictLower7.lean#L14)
- [`Cert.Lower8.strict_signs`](Leech24/StrictLower8.lean#L14)
- [`Cert.Lower9.strict_signs`](Leech24/StrictLower9.lean#L14)
- [`Cert.Lower10.strict_signs`](Leech24/StrictLower10.lean#L14)
- [`Cert.Lower11.strict_signs`](Leech24/StrictLower11.lean#L14)
- [`Cert.Lower12.strict_signs`](Leech24/StrictLower12.lean#L14)
- [`Cert.Lower13.strict_signs`](Leech24/StrictLower13.lean#L14)
- [`Cert.Lower14.strict_signs`](Leech24/StrictLower14.lean#L14)
