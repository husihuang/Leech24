# Reading the manuscript with Lean

The 104-page version of *Lattice packing and covering in dimension 24* has 23 numbered theorems, propositions, lemmas and examples. The entries below follow the order of that manuscript. Each link opens the source declaration. All Lean names in this file are relative to the namespace `Leech24`.

After `lake build Leech24`, run `lake env lean Audit.lean`. The audit checks the axiom dependencies of every project declaration and then prints the types indexed below. These are also in the latest axiom log in [validation](validation/). See [DISPLAYS.md](DISPLAYS.md) for the 110 tagged formulas, 25 tables and the clarifications to (14) and Table 15 (C3). See [COVERAGE.md](COVERAGE.md) for the notation and proof methods.

The correspondence between the English statement and its formal interpretation is a mathematical judgment. Lean checks the formal statements. A proof may take a different route from the manuscript, and several entries use more general statements or combine a construction with its consequences. The Python checks in Appendix I run independently of the Lean proofs. Some of these checks share inputs.

## Main results

### Theorem A (p. 1). Optimality and uniqueness

The two radii use the ambient Euclidean norm. The conclusion quantifies over a positive dilation and a surjective real linear isometry. The code defining the comparison lattice is fixed.

- [`Specification.theorem_A`](Leech24/SpecificationMetric.lean#L79)
- [`Packing.theorem_A`](Leech24/Optimality.lean#L51)
- [`Packing.normalized`](Leech24/Normalized.lean#L22)
- [`Packing.standard_radii`](Leech24/RadiusTests.lean#L56)

### Theorem B (p. 2). Stability and reconstruction

The packing radius is one. The infimum defining Δ is attained. The correction is a function of the nonzero vectors of squared norm less than five. The short-vector gap follows from the covering bound.

- [`Specification.theorem_B`](Leech24/SpecificationProof.lean#L40)
- [`Stability.theorem_B`](Leech24/GlobalStability.lean#L55)
- [`Stability.delta_spec`](Leech24/Attainment.lean#L45)
- [`Stability.near_gap`](Leech24/GlobalStability.lean#L47)
- [`Stability.near_recovery`](Leech24/GlobalStability.lean#L41)

## Main text

### Lemma 1.1 (p. 3). Parity dichotomy

The second case has as many unoriented lines as the real dimension. Specializing the dimension to 24 gives the statement in the text.

- [`parity_dichotomy`](Leech24/Parity.lean#L98)

### Lemma 1.2 (p. 4). Minimum in the dual

The strict bound is on squared length. Membership in the dual is phrased by integrality of scalar products.

- [`dual_minimum`](Leech24/DualMinimum.lean#L68)

### Lemma 2.1 (p. 5). Four-line switch

The conclusion reorients the same four labels to make each mixed inner product negative. The all-plus output has depth in [2σ,T/2] and the other output group is positive.

- [`Switch.Quad.switching_depth`](Leech24/Switching.lean#L84)

### Lemma 3.1 (p. 9). Frame construction

The structure Decomposition stores the columns and the exact integral intersection. The zero-defect case preserves squared lengths.

- [`Extraction.frame_lemma`](Leech24/FrameLemma.lean#L68)
- [`Extraction.Decomposition.represents`](Leech24/FrameLemma.lean#L53)
- [`Extraction.Decomposition.exact_grid`](Leech24/FrameLemma.lean#L54)
- [`Extraction.Decomposition.window`](Leech24/FrameLemma.lean#L55)
- [`Extraction.Prepared.orthogonal`](Leech24/FrameLemma.lean#L30)

### Proposition 3.2 (p. 11). Trace and squared Frobenius norm

The numerical rows are the cap lemmas in FrameCaps.lean. The squared norm in (17) includes the off-diagonal entries.

- [`Extraction.Prepared.trace_min`](Leech24/FrameTrace.lean#L27)
- [`Extraction.Prepared.trace_max`](Leech24/FrameTrace.lean#L66)
- [`Extraction.Prepared.frob`](Leech24/GramTrace.lean#L37)
- [`Extraction.Prepared.cap_80`](Leech24/FrameCaps.lean#L54)

### Proposition 4.1 (p. 13). Two-torsion estimate

The first entry uses explicit coordinates and representatives. The second constructs intrinsic data from the two lattices. The complex determinant occurs through its square root in an absolute value.

- [`Representatives.equation22`](Leech24/Torsion.lean#L102)
- [`lattice_torsion_bound`](Leech24/LatticeBound.lean#L90)

### Lemma 4.2 (p. 15). Counting short vectors

The same choice of intermediate lattice is used in the estimates. The indicator in (27) has an open upper endpoint at 16/3.

- [`Intermediate.choose`](Leech24/Equation23.lean#L27)
- [`Intermediate.Choice.equation27`](Leech24/Equation27.lean#L28)

### Proposition 6.1 (p. 19). Exclusion of small indices

The integer exponents d and ℓ come from the cardinalities of the 2-torsion and its radical. The comparison uses the gap of the chosen frame. The gap is obtained in the proof of the main result.

- [`Extraction.index_parameter`](Leech24/IndexParameter.lean#L15)
- [`Extraction.parameter_exists`](Leech24/IndexParameter.lean#L33)

## Appendices

### Proposition A.1 (p. 27). Solid-angle inequality

The local statements use the normalized integrals for a diagram. The tiling argument proves the global strict inequality under just the lattice and metric hypotheses.

- [`Angle.Diagram.local_A7`](Leech24/LocalAngle.lean#L54)
- [`Angle.Diagram.local_H4`](Leech24/LocalAngle.lean#L45)
- [`Tiling.equation2`](Leech24/Equation2.lean#L23)

### Theorem B.1 (p. 31). Finite classification

The inputs include the exact grid intersection, quotient-size interval, metric window and the excluded axial dual vectors from the setup in Appendix B. The conclusion gives the index, minimum, code and sign change.

- [`Frame.equation_B1`](Leech24/FiniteTheorem.lean#L25)

### Example B.2 (p. 39). A nonzero mixed moment

The universal statement takes a weight-16 word and the two indices. The witness exhibits a particular choice. The means vanish separately and the mixed average is 1/8.

- [`Mixed.mixed_moment`](Leech24/MixedMoment.lean#L42)
- [`Mixed.witness`](Leech24/MixedMoment.lean#L54)

### Example B.3 (p. 43). A missing layer at order three

The exact sets of lifts are given as ranges of explicit functions. There are 22 lifts at layer 46 and four at layer 58.

- [`Ternary.example3`](Leech24/LiftLists.lean#L46)
- [`Ternary.b3_0_46`](Leech24/LiftExamples.lean#L22)
- [`Ternary.b3_0_58`](Leech24/LiftExamples.lean#L26)

### Example B.4 (p. 43). Two kinds of lifts at order seven

The three lifts at layer 276 and all eight at layer 332 are included. The second layer contains the simultaneous change at three coordinates.

- [`Ternary.example7`](Leech24/LiftLists.lean#L51)
- [`Ternary.b7_1_276`](Leech24/LiftExamples.lean#L34)
- [`Ternary.b7_1_332`](Leech24/LiftExamples.lean#L38)

### Theorem C.1 (p. 47). Rigidity of a deformed Leech lattice

The trace is written as the sum of squared lengths of the images of an orthonormal basis. The proof also allows the endpoint 126/5.

- [`SpectrumGrid.rigidity`](Leech24/EquationF1.lean#L34)

### Proposition C.2 (p. 54). Extremal directions of the third shell

The first two assertions give the bound and the equality case. The last states that π/4 is the least admissible angle.

- [`Rigidity.directions`](Leech24/EightDirections.lean#L42)
- [`Rigidity.directions_eq`](Leech24/EightDirections.lean#L46)
- [`Rigidity.covering_angle`](Leech24/DirectionAngle.lean#L28)

### Proposition D.1 (p. 63). The spherical 11-design

The first theorem compares the finite average of any real multivariate polynomial of total degree at most eleven with the normalized surface integral on the unit sphere. It is deduced by polarization and rotation invariance from the directional moments.

- [`Design.spherical_11_design`](Leech24/DesignPolynomial.lean#L68)
- [`Frame.Shell.spherical_design`](Leech24/ElevenDesign.lean#L52)
- [`Design.direction_integral`](Leech24/DesignMeasure.lean#L70)
- [`Design.polarize`](Leech24/DesignPolarize.lean#L55)

### Proposition D.2 (p. 64). Orthogonal invariance of tensors

The finite index type has at most eight entries. Symmetry in one designated pair suffices, so in particular the theorem applies to the first two entries in the paper.

- [`Symmetry.tensor_invariance`](Leech24/TensorTheorem.lean#L59)

### Theorem F.1 (p. 71). Quantitative deformation bounds

The trace excess is nonnegative. The equality characterization and both slope estimates include the two indicated upper endpoints.

- [`SpectrumGrid.equation_F1`](Leech24/EquationF1.lean#L56)

### Proposition F.2 (p. 74). The simplex estimates

The first two entries apply to every squared covering bound. The third supplies the actual squared covering radius.

- [`Simplex.eq_F5`](Leech24/SimplexSlope.lean#L59)
- [`Simplex.eq_F6`](Leech24/LocalSlope.lean#L47)
- [`SpectrumGrid.image_cover`](Leech24/EquationF1.lean#L21)

### Proposition F.3 (p. 76). The 25-point threshold

Both comparisons have the same sharp threshold 24/519467 for the squared ratio, since there is only one component. One can attain a tie at the endpoint and obtain entry beyond it.

- [`ExteriorBounds.sharp25`](Leech24/SharpThresholds.lean#L90)
- [`ExteriorBounds.Family.tie`](Leech24/CrossThreshold.lean#L44)
- [`ExteriorBounds.Family.enter`](Leech24/CrossThreshold.lean#L50)

### Proposition F.4 (p. 78). Cycle comparisons

The three pairs of greatest thresholds use the smallest and the largest component radius. The weighted comparison includes the uniform average. The estimate at an arbitrary center also bounds the error in displacement.

- [`ExteriorBounds.sharp7`](Leech24/SharpThresholds.lean#L78)
- [`ExteriorBounds.sharp9`](Leech24/SharpThresholds.lean#L84)
- [`ExteriorBounds.sharp25`](Leech24/SharpThresholds.lean#L90)
- [`ExteriorBounds.Family.equation_F14`](Leech24/ExteriorInequality.lean#L27)
- [`ExteriorBounds.Family.equation_F15`](Leech24/ExteriorInequality.lean#L55)

## Selected additional checks

### From the coordinate statements to the internal definitions

[Specification.lean](Leech24/Specification.lean) states both results using only mathlib imports. The coordinate formula for the code and the lattice is explicit. The two radii are specified by ordinary distances, including a deepest point. The error is the square root of a sum of 576 squares.

- [`Specification.code_eq`](Leech24/SpecificationMetric.lean#L15)
- [`Specification.leech_eq`](Leech24/SpecificationMetric.lean#L28)
- [`Specification.radii`](Leech24/SpecificationMetric.lean#L38)
- [`Specification.error_eq`](Leech24/SpecificationProof.lean#L17)
- [`Specification.errors_eq`](Leech24/SpecificationProof.lean#L33)

### Geometric normalization

- [`Packing.packing_spec`](Leech24/Shortest.lean#L38)
- [`Packing.nearest_spec`](Leech24/Farthest.lean#L25)
- [`Packing.covering_spec`](Leech24/Farthest.lean#L50)
- [`Packing.covering_sq_le`](Leech24/RadiusTests.lean#L39)
- [`Frame.Standard.star_golay`](Leech24/GolayBound.lean#L100)
- [`Frame.Standard.standard_volume`](Leech24/ModelVolume.lean#L65)

### Section 3. The active columns and the endpoint argument

This proof follows the completed square in (14). For any auxiliary lower bound, the positive part decreases or stays zero. The argument inside it may increase if the lower bound is negative.

- [`Extraction.active_equation13`](Leech24/VertexColumns.lean#L15)
- [`Extraction.Columns.Y_small`](Leech24/VertexColumns.lean#L62)
- [`Extraction.equation14`](Leech24/FrameCompletion.lean#L34)
- [`Extraction.positive_part_antitone`](Leech24/FrameMonotone.lean#L41)
- [`Extraction.Columns.endpoint_exclusion`](Leech24/FrameEndpoint.lean#L46)

### Recognition and rigidity

- [`Packing.reduction`](Leech24/TraceReduction.lean#L24)
- [`Packing.uniqueness`](Leech24/Normalized.lean#L16)
- [`Symmetry.equation_C7`](Leech24/EquationC7.lean#L37)
- [`Extraction.Decomposition.index_range`](Leech24/FrameIndex.lean#L52)

### Appendix B. Full counts and a change of generator

- [`Ternary.equation_B7`](Leech24/EquationB7.lean#L20)
- [`Ternary.agreement`](Leech24/EquationB7.lean#L53)
- [`Ternary.rotation`](Leech24/BlockRotation.lean#L64)

### Appendix B. The first three tables

The order-four argument uses the dimension over the binary field. The conditional shortening estimate retains the term from the balance constraint until the size is fixed.

- [`Shortened.first_zero`](Leech24/OriginalChecks.lean#L14)
- [`Shortened.table_B1`](Leech24/OriginalBound.lean#L57)
- [`Frame.table_B2`](Leech24/TableB2.lean#L21)
- [`Shortened.equation_B9`](Leech24/ConditionalRow.lean#L15)
- [`Shortened.residual`](Leech24/OriginalBound.lean#L20)
- [`Shortened.table_B3`](Leech24/OriginalBound.lean#L64)

### Appendix B. The complete input range in Table 10 (B4)

The outcomes distinguish the existence of a lift below the minimum, a strict loss of allowed vectors and equality of the two sets through the cutoff. Each retained set lies in the full set, including on individual layers. The final sums include the required signs and multipliers.

- [`Comparison.every3`](Leech24/ProfileDecisions.lean#L54)
- [`Comparison.every7`](Leech24/ProfileDecisions.lean#L41)
- [`Comparison.four_iff`](Leech24/ProfileInputs.lean#L31)
- [`Comparison.six_iff`](Leech24/ProfileInputs.lean#L38)
- [`Comparison.table_B4_inputs`](Leech24/ProfileSweep.lean#L92)

### Appendix B. Lifts, changed generators and layer counts

The checks distinguish counting legal lifts on each layer from testing whether a layer has any missing lifts. The separate change-of-generator test gives 35,368 changes.

- [`Comparison.profile_exact`](Leech24/ExactProfile.lean#L80)
- [`Comparison.undercount`](Leech24/StrictLayer.lean#L32)
- [`Comparison.indicator`](Leech24/RotationCount.lean#L22)
- [`Comparison.changed_count`](Leech24/RotationCount.lean#L64)
- [`Shortened.Example.full_columns`](Leech24/FractionColumns.lean#L17)
- [`Shortened.Example.survivors`](Leech24/FractionColumns.lean#L43)

### Appendix B. Size bounds and the fractional example

The bound for each of the 35 entries uses a unit mass at zero and arbitrary nonnegative masses on the remaining types. At effective length 15, the sharp optimum 48/5 is proved with all 65 layers and all 64 signed character constraints. The value of the conditional expression at B = 16 is 96.

- [`Shortened.table_B5`](Leech24/ShorteningBound.lean#L70)
- [`Shortened.Example.columns`](Leech24/FractionCheck.lean#L22)
- [`Shortened.Example.discard`](Leech24/FractionCheck.lean#L29)
- [`Shortened.Example.table_B6`](Leech24/FractionOptimum.lean#L67)
- [`Shortened.Example.equation_B9`](Leech24/FractionOptimum.lean#L74)
- [`Shortened.Example.conditional_row`](Leech24/FractionOptimum.lean#L79)

### Appendix C. The three projected sections

The sections have 93,150, 48,600 and 4,050 vectors, respectively. Their normalized images integrate every real polynomial through degrees 7, 5 and 1, in any orthonormal coordinates on the complement. The revised caption of Table 15 (C3) counts vectors in signed sections, correcting the reference to antipodal pairs in the 22 December version. See [DISPLAYS.md](DISPLAYS.md) for the correction.

- [`Sections.project_inj`](Leech24/SectionProject.lean#L38)
- [`Sections.count_six`](Leech24/PositiveSections.lean#L38)
- [`Sections.count_ten`](Leech24/PositiveSections.lean#L52)
- [`Sections.table_C3`](Leech24/TableC3.lean#L32)

### Appendices C, D and F. Explicit certificates

- [`SignedWeights.table_C2`](Leech24/TableC2.lean#L21)
- [`Counting.table_D2`](Leech24/TableD2.lean#L17)
- [`Counting.table_F3`](Leech24/TableD2.lean#L20)
- [`Counting.totals_F8`](Leech24/TableD2.lean#L27)

### Appendix D. Auxiliary intrusion argument

- [`Intrusion.eq_D5`](Leech24/EquationD5.lean#L41)
- [`Intrusion.mark_test`](Leech24/IntegerMarks.lean#L54)
- [`Intrusion.isolate`](Leech24/SingleTarget.lean#L20)
- [`Intrusion.density_intrusion`](Leech24/DensityIntrusion.lean#L37)
- [`Intrusion.no_tail`](Leech24/BudgetCutoff.lean#L51)

### Appendix F. Centers and the simplex

- [`ExteriorBounds.Family.center`](Leech24/CycleCenters.lean#L80)
- [`ExteriorBounds.Equalizes.unique`](Leech24/CycleCenters.lean#L69)
- [`Simplex.eq_F7`](Leech24/SimplexCenter.lean#L32)

### Appendix G. Relaxation and recovery

- [`Tiling.Near.equation_G4`](Leech24/EquationG4.lean#L23)
- [`Stability.eq_G8`](Leech24/Reconstruction.lean#L31)
- [`Stability.near_gram`](Leech24/GramRounding.lean#L55)
- [`Stability.optimal_order`](Leech24/OptimalOrder.lean#L52)

### Appendix C. Cycle duality and the vertex table

The primal and dual extrema are attained for every positive cycle length and every positive total of the input vector. A maximizing vertex exists. The counts refer to actual extreme points and dihedral orbits.

- [`Cycles.Vertices.equation_C3`](Leech24/CycleStrong.lean#L81)
- [`Cycles.Vertices.table_C1`](Leech24/TableC1.lean#L31)

### Appendix H. A sign test on a Delaunay simplex

The proof constructs an explicit full lattice and an affinely independent set of 25 sites. All lattice points are included in the empty-sphere test. The weighted term equals 80937/344375 and the difference between the two squared distances equals 1/84.

- [`StarTest.sign_test`](Leech24/StarMidpoint.lean#L46)
- [`StarTest.midpoint`](Leech24/StarMidpoint.lean#L32)

### Appendix H. Class weights

The radial factor is arbitrary. The examples include every multiplicity from zero to 23 at squared length eight, with any positive perturbation parameter.

- [`Selection.shared_range`](Leech24/SharedWeight.lean#L62)
- [`Selection.equation_H6`](Leech24/EquationH6.lean#L49)
- [`Selection.shared_total`](Leech24/EquationH6.lean#L64)
- [`Selection.shared_original`](Leech24/SharedOriginal.lean#L36)
- [`Ties.outside`](Leech24/TiedAxes.lean#L74)
- [`Ties.examples`](Leech24/TieMultiplicity.lean#L88)

### Appendix H. The two switching tests

The two explicit positive forms and lattices admit finite checks with 398 and 244 entries. There is also a proof of the exterior bound and an explicit hole obstructing the requisite covering.

- [`SwitchTest.dim24`](Leech24/GlueLattice.lean#L37)
- [`SwitchTest.rank`](Leech24/GlueSpan.lean#L38)
- [`SwitchTest.counts`](Leech24/GlueMinima.lean#L33)
- [`SwitchTest.minimum`](Leech24/GlueMinima.lean#L49)
- [`SwitchTest.gap`](Leech24/GlueMinima.lean#L64)
- [`SwitchTest.fails_cover`](Leech24/GlueMinima.lean#L86)
- [`SwitchTest.table_H2`](Leech24/GlueSwitch.lean#L66)
- [`SwitchTest.first`](Leech24/GlueExamples.lean#L32)
- [`SwitchTest.second`](Leech24/GlueExamples.lean#L58)
- [`SwitchTest.unique_short`](Leech24/GlueExamples.lean#L18)

### Appendix H. A sharp endpoint for three labels

The squared length 16/3 is attained. Every signed sum of the three vectors has squared length 16.

- [`TripleTest.two_cosets`](Leech24/TripleCoordinates.lean#L65)
- [`TripleTest.minimum`](Leech24/TripleMinimum.lean#L56)
- [`TripleTest.minimum_at_glue`](Leech24/TripleSharp.lean#L65)
- [`TripleTest.nonzero`](Leech24/TripleSharp.lean#L42)
- [`TripleTest.separate`](Leech24/TripleSharp.lean#L45)
- [`TripleTest.sum_class`](Leech24/TripleSharp.lean#L55)
- [`TripleTest.signs`](Leech24/TripleSharp.lean#L70)

### Strict signs on the primal and dual rays

All 36 strict pair checks are included in the root. Each checks the two infinite rays, including their initial points. The finite intervals for the corrected functions are checked separately.

- [`Cert.PairData.strict_of_test`](Leech24/StrictPairs.lean#L25)
- [`Cert.Angle.strict_signs`](Leech24/StrictAngle.lean#L14)
- [`Cert.Density2.strict_signs`](Leech24/StrictDensity2.lean#L14)
- [`Cert.Lower0.strict_signs`](Leech24/StrictLower0.lean#L14)
- [`Cert.Theta0.strict_signs`](Leech24/StrictTheta0.lean#L14)

### Appendix I.3. The explicit phase test

There are 48 cosets of the even grid, eight elements of order dividing two and two in the radical. The frequency is the coordinate vector with index 3, using indices 0 through 23. The first transform, its eight translations and the second transform are statements about convergent series. For this example, taking a principal square root after the product gives exactly the negative of the prescribed factor.

- [`PhaseTest.generators`](Leech24/PhaseLattice.lean#L21)
- [`PhaseTest.separate`](Leech24/PhaseCosets.lean#L26)
- [`PhaseTest.size`](Leech24/PhasePresentation.lean#L24)
- [`PhaseTest.all_lifts`](Leech24/PhasePresentation.lean#L41)
- [`PhaseTest.radical`](Leech24/PhaseRadical.lean#L57)
- [`PhaseTest.allowed`](Leech24/PhaseRadical.lean#L103)
- [`PhaseTest.value`](Leech24/PhaseBranch.lean#L49)
- [`PhaseTest.wrong_branch`](Leech24/PhaseBranch.lean#L58)
- [`PhaseTest.theta_converges`](Leech24/PhaseIdentities.lean#L35)
- [`PhaseTest.first`](Leech24/PhaseIdentities.lean#L40)
- [`PhaseTest.second`](Leech24/PhaseIdentities.lean#L58)
- [`PhaseTest.torsion`](Leech24/PhaseIdentities.lean#L67)

### Appendix I.3. Strict inequalities at both steps

At the zero coset, the frequencies e₃ + e₁ and e₃ + e₇ give equal Gaussian weights and opposite nonzero averages. In the second sum, 0 and r + e₃ + e₅ both pass the dual constraint and have opposite signs. Removing k₀ strictly increases the modulus of the sum. Both triangle inequalities in the argument for (22) are strict on the specified test lattice.

- [`PhaseTest.opposite_walsh`](Leech24/PhaseWalsh.lean#L46)
- [`PhaseTest.opposite`](Leech24/PhaseAverage.lean#L48)
- [`PhaseTest.nonzero`](Leech24/PhaseAverage.lean#L51)
- [`PhaseTest.strict_average`](Leech24/PhaseAverage.lean#L72)
- [`PhaseTest.survives`](Leech24/PhaseWitness.lean#L33)
- [`PhaseTest.at_witness`](Leech24/PhaseWitness.lean#L67)
- [`PhaseTest.at_zero`](Leech24/PhaseWitness.lean#L60)
- [`PhaseTest.missing_frequency`](Leech24/PhaseCancellation.lean#L81)
- [`PhaseTest.strict_steps`](Leech24/PhaseStrict.lean#L19)
- [`PhaseTest.strict_torsion`](Leech24/PhaseStrict.lean#L30)

### Appendix I.3. Detecting each of the three sign errors

The dual sum uses the reduced representatives in the numerical test. For its original signs, twice the sum multiplied by the Poisson factor has real part in (−9, −8). Reversing the sign of the constant phase puts it in (−2, −1). Reversing the shift puts it in (3, 4). The nonvanishing also distinguishes the opposite square root. Section I.3 of the paper uses a higher precision for its separate diagnostic.

- [`PhaseTest.point_eval`](Leech24/PhaseEntries.lean#L39)
- [`PhaseTest.shift_grid`](Leech24/PhaseEntries.lean#L35)
- [`PhaseTest.normal_dual`](Leech24/PhaseSigns.lean#L54)
- [`PhaseTest.primal_sum`](Leech24/PhaseSigns.lean#L35)
- [`PhaseTest.test_normal`](Leech24/PhaseSums.lean#L59)
- [`PhaseTest.normal_total`](Leech24/PhaseSums.lean#L42)
- [`PhaseTest.split_product`](Leech24/PhaseProductIdentity.lean#L20)
- [`PhaseTest.rectangular`](Leech24/PhaseProducts.lean#L22)
- [`PhaseTest.parity_sum`](Leech24/PhaseProducts.lean#L61)
- [`PhaseTest.cutoff`](Leech24/PhaseCutoff.lean#L26)
- [`PhaseTest.enclose_total`](Leech24/PhaseWindow.lean#L45)
- [`PhaseTest.separates`](Leech24/PhaseErrors.lean#L34)
- [`PhaseTest.theta_nonzero`](Leech24/PhaseErrors.lean#L42)
- [`PhaseTest.wrong_constant`](Leech24/PhaseErrors.lean#L48)
- [`PhaseTest.wrong_shift`](Leech24/PhaseErrors.lean#L56)
- [`PhaseTest.wrong_root`](Leech24/PhaseErrors.lean#L64)
- [`PhaseTest.phase_diagnostic`](Leech24/PhaseErrors.lean#L75)
