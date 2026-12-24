import Leech24
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Audit the transitive dependencies of all declarations in the project

The traversal uses the same kernel-environment routine as `#print axioms`.
A common visited set keeps the audit linear in the reachable declarations.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut st : Lean.CollectAxioms.State := {}
  let mut modules := 0
  let mut theorems := 0
  let mut declarations := 0
  for idx in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[idx]!
    if (`Leech24).isPrefixOf m then
      modules := modules + 1
      for ci in env.header.moduleData[idx]!.constants do
        declarations := declarations + 1
        if let .thmInfo _ := ci then
          theorems := theorems + 1
        let (_, next) := ((CollectAxioms.collect ci.name).run env).run st
        st := next
  if modules < 2 || theorems = 0 then throwError "No proof modules imported"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for ax in st.axioms do
    if !allowed.contains ax then throwError "Unapproved dependency {ax}"
  logInfo m!"Leech24 audit passed. Modules {modules}, declarations {declarations}, theorem declarations {theorems}."
  logInfo m!"All transitive axioms {st.axioms}"

/-!
## Manuscript statements and selected supporting results

The page numbers refer to the 104-page English version.
-/

-- Public statements in coordinates
#print Leech24.Specification.generator
#print Leech24.Specification.code
#print Leech24.Specification.leech
#print Leech24.Specification.Full
#print Leech24.Specification.Radii
#print Leech24.Specification.error
#print Leech24.Specification.A
#print Leech24.Specification.B

-- Theorem A (p. 1). Optimality and uniqueness
#check Leech24.Specification.theorem_A
#print axioms Leech24.Specification.theorem_A
#check Leech24.Packing.theorem_A
#print axioms Leech24.Packing.theorem_A
#check Leech24.Packing.normalized
#check Leech24.Packing.standard_radii

-- Theorem B (p. 2). Stability and reconstruction
#check Leech24.Specification.theorem_B
#print axioms Leech24.Specification.theorem_B
#check Leech24.Stability.theorem_B
#print axioms Leech24.Stability.theorem_B
#check Leech24.Stability.delta_spec
#check Leech24.Stability.near_gap
#check Leech24.Stability.near_recovery
#print axioms Leech24.Stability.near_recovery

-- Lemma 1.1 (p. 3). Parity dichotomy
#check Leech24.parity_dichotomy

-- Lemma 1.2 (p. 4). Minimum in the dual
#check Leech24.dual_minimum

-- Lemma 2.1 (p. 5). Four-line switch
#check Leech24.Switch.Quad.switching_depth

-- Lemma 3.1 (p. 9). Frame construction
#check Leech24.Extraction.frame_lemma
#check Leech24.Extraction.Decomposition.represents
#check Leech24.Extraction.Decomposition.exact_grid
#check Leech24.Extraction.Decomposition.window
#check Leech24.Extraction.Prepared.orthogonal

-- Proposition 3.2 (p. 11). Trace and squared Frobenius norm
#check Leech24.Extraction.Prepared.trace_min
#check Leech24.Extraction.Prepared.trace_max
#check Leech24.Extraction.Prepared.frob
#check Leech24.Extraction.Prepared.cap_80

-- Proposition 4.1 (p. 13). Two-torsion estimate
#check Leech24.Representatives.equation22
#check Leech24.lattice_torsion_bound

-- Lemma 4.2 (p. 15). Counting short vectors
#check Leech24.Intermediate.choose
#check Leech24.Intermediate.Choice.equation27

-- Proposition 6.1 (p. 19). Exclusion of small indices
#check Leech24.Extraction.index_parameter
#check Leech24.Extraction.parameter_exists

-- Proposition A.1 (p. 27). Solid-angle inequality
#check Leech24.Angle.Diagram.local_A7
#check Leech24.Angle.Diagram.local_H4
#check Leech24.Tiling.equation2

-- Theorem B.1 (p. 31). Finite classification
#check Leech24.Frame.equation_B1

-- Example B.2 (p. 39). A nonzero mixed moment
#check Leech24.Mixed.mixed_moment
#print axioms Leech24.Mixed.mixed_moment
#check Leech24.Mixed.witness

-- Example B.3 (p. 43). A missing layer at order three
#check Leech24.Ternary.example3
#check Leech24.Ternary.b3_0_46
#check Leech24.Ternary.b3_0_58

-- Example B.4 (p. 43). Two kinds of lifts at order seven
#check Leech24.Ternary.example7
#check Leech24.Ternary.b7_1_276
#check Leech24.Ternary.b7_1_332

-- Theorem C.1 (p. 47). Rigidity of a deformed Leech lattice
#check Leech24.SpectrumGrid.rigidity
#print axioms Leech24.SpectrumGrid.rigidity

-- Proposition C.2 (p. 54). Extremal directions of the third shell
#check Leech24.Rigidity.directions
#check Leech24.Rigidity.directions_eq
#check Leech24.Rigidity.covering_angle

-- Proposition D.1 (p. 63). The spherical 11-design
#check Leech24.Design.spherical_11_design
#print axioms Leech24.Design.spherical_11_design
#check Leech24.Frame.Shell.spherical_design
#check Leech24.Design.direction_integral
#check Leech24.Design.polarize

-- Proposition D.2 (p. 64). Orthogonal invariance of tensors
#check Leech24.Symmetry.tensor_invariance

-- Theorem F.1 (p. 71). Quantitative deformation bounds
#check Leech24.SpectrumGrid.equation_F1
#print axioms Leech24.SpectrumGrid.equation_F1

-- Proposition F.2 (p. 74). The simplex estimates
#check Leech24.Simplex.eq_F5
#check Leech24.Simplex.eq_F6
#check Leech24.SpectrumGrid.image_cover

-- Proposition F.3 (p. 76). The 25-point threshold
#check Leech24.ExteriorBounds.sharp25
#check Leech24.ExteriorBounds.Family.tie
#check Leech24.ExteriorBounds.Family.enter

-- Proposition F.4 (p. 78). Cycle comparisons
#check Leech24.ExteriorBounds.sharp7
#check Leech24.ExteriorBounds.sharp9
#check Leech24.ExteriorBounds.Family.equation_F14
#check Leech24.ExteriorBounds.Family.equation_F15

-- From the coordinate statements to the internal definitions
#check Leech24.Specification.code_eq
#check Leech24.Specification.leech_eq
#check Leech24.Specification.radii
#check Leech24.Specification.error_eq
#check Leech24.Specification.errors_eq

-- Geometric normalization
#check Leech24.Packing.packing_spec
#check Leech24.Packing.nearest_spec
#check Leech24.Packing.covering_spec
#check Leech24.Packing.covering_sq_le
#check Leech24.Frame.Standard.star_golay
#check Leech24.Frame.Standard.standard_volume

-- Section 3. The active columns and the endpoint argument
#check Leech24.Extraction.active_equation13
#check Leech24.Extraction.Columns.Y_small
#check Leech24.Extraction.equation14
#check Leech24.Extraction.positive_part_antitone
#check Leech24.Extraction.Columns.endpoint_exclusion
#print axioms Leech24.Extraction.Columns.endpoint_exclusion

-- Recognition and rigidity
#check Leech24.Packing.reduction
#check Leech24.Packing.uniqueness
#check Leech24.Symmetry.equation_C7
#check Leech24.Extraction.Decomposition.index_range

-- Appendix B. Full counts and a change of generator
#check Leech24.Ternary.equation_B7
#check Leech24.Ternary.agreement
#print axioms Leech24.Ternary.agreement
#check Leech24.Ternary.rotation

-- Appendix B. The first three tables
#check Leech24.Shortened.first_zero
#check Leech24.Shortened.table_B1
#check Leech24.Frame.table_B2
#check Leech24.Shortened.equation_B9
#check Leech24.Shortened.residual
#check Leech24.Shortened.table_B3
#print axioms Leech24.Shortened.table_B3

-- Appendix B. The complete input range in Table 10 (B4)
#check Leech24.Comparison.every3
#check Leech24.Comparison.every7
#check Leech24.Comparison.four_iff
#check Leech24.Comparison.six_iff
#check Leech24.Comparison.table_B4_inputs
#print axioms Leech24.Comparison.table_B4_inputs

-- Appendix B. Lifts, changed generators and layer counts
#check Leech24.Comparison.profile_exact
#check Leech24.Comparison.undercount
#check Leech24.Comparison.indicator
#check Leech24.Comparison.changed_count
#print axioms Leech24.Comparison.changed_count
#check Leech24.Shortened.Example.full_columns
#check Leech24.Shortened.Example.survivors

-- Appendix B. Size bounds and the fractional example
#check Leech24.Shortened.table_B5
#print axioms Leech24.Shortened.table_B5
#check Leech24.Shortened.Example.columns
#check Leech24.Shortened.Example.discard
#check Leech24.Shortened.Example.table_B6
#print axioms Leech24.Shortened.Example.table_B6
#check Leech24.Shortened.Example.equation_B9
#check Leech24.Shortened.Example.conditional_row

-- Appendix C. The three projected sections
#check Leech24.Sections.project_inj
#check Leech24.Sections.count_six
#check Leech24.Sections.count_ten
#check Leech24.Sections.table_C3
#print axioms Leech24.Sections.table_C3

-- Appendices C, D and F. Explicit certificates
#check Leech24.SignedWeights.table_C2
#print axioms Leech24.SignedWeights.table_C2
#check Leech24.Counting.table_D2
#print axioms Leech24.Counting.table_D2
#check Leech24.Counting.table_F3
#check Leech24.Counting.totals_F8

-- Appendix D. Auxiliary intrusion argument
#check Leech24.Intrusion.eq_D5
#check Leech24.Intrusion.mark_test
#check Leech24.Intrusion.isolate
#check Leech24.Intrusion.density_intrusion
#print axioms Leech24.Intrusion.density_intrusion
#check Leech24.Intrusion.no_tail

-- Appendix F. Centers and the simplex
#check Leech24.ExteriorBounds.Family.center
#check Leech24.ExteriorBounds.Equalizes.unique
#check Leech24.Simplex.eq_F7

-- Appendix G. Relaxation and recovery
#check Leech24.Tiling.Near.equation_G4
#check Leech24.Stability.eq_G8
#check Leech24.Stability.near_gram
#check Leech24.Stability.optimal_order
#print axioms Leech24.Stability.optimal_order

-- Appendix C. Cycle duality and the vertex table
#check Leech24.Cycles.Vertices.equation_C3
#print axioms Leech24.Cycles.Vertices.equation_C3
#check Leech24.Cycles.Vertices.table_C1
#print axioms Leech24.Cycles.Vertices.table_C1

-- Appendix H. A sign test on a Delaunay simplex
#check Leech24.StarTest.sign_test
#check Leech24.StarTest.midpoint

-- Appendix H. Class weights
#check Leech24.Selection.shared_range
#check Leech24.Selection.equation_H6
#check Leech24.Selection.shared_total
#check Leech24.Selection.shared_original
#check Leech24.Ties.outside
#check Leech24.Ties.examples
#print axioms Leech24.Ties.examples

-- Appendix H. The two switching tests
#check Leech24.SwitchTest.dim24
#check Leech24.SwitchTest.rank
#check Leech24.SwitchTest.counts
#check Leech24.SwitchTest.minimum
#check Leech24.SwitchTest.gap
#check Leech24.SwitchTest.fails_cover
#check Leech24.SwitchTest.table_H2
#check Leech24.SwitchTest.first
#check Leech24.SwitchTest.second
#check Leech24.SwitchTest.unique_short

-- Appendix H. A sharp endpoint for three labels
#check Leech24.TripleTest.two_cosets
#check Leech24.TripleTest.minimum
#check Leech24.TripleTest.minimum_at_glue
#check Leech24.TripleTest.nonzero
#check Leech24.TripleTest.separate
#check Leech24.TripleTest.sum_class
#check Leech24.TripleTest.signs

-- Strict signs on the primal and dual rays
#check Leech24.Cert.PairData.strict_of_test
#check Leech24.Cert.Angle.strict_signs
#check Leech24.Cert.Density2.strict_signs
#check Leech24.Cert.Lower0.strict_signs
#check Leech24.Cert.Theta0.strict_signs

-- Appendix I.3. The explicit phase test
#check Leech24.PhaseTest.generators
#check Leech24.PhaseTest.separate
#check Leech24.PhaseTest.size
#check Leech24.PhaseTest.all_lifts
#check Leech24.PhaseTest.radical
#check Leech24.PhaseTest.allowed
#check Leech24.PhaseTest.value
#check Leech24.PhaseTest.wrong_branch
#check Leech24.PhaseTest.theta_converges
#check Leech24.PhaseTest.first
#print axioms Leech24.PhaseTest.first
#check Leech24.PhaseTest.second
#print axioms Leech24.PhaseTest.second
#check Leech24.PhaseTest.torsion

-- Appendix I.3. Strict inequalities at both steps
#check Leech24.PhaseTest.opposite_walsh
#check Leech24.PhaseTest.opposite
#check Leech24.PhaseTest.nonzero
#check Leech24.PhaseTest.strict_average
#check Leech24.PhaseTest.survives
#check Leech24.PhaseTest.at_witness
#check Leech24.PhaseTest.at_zero
#check Leech24.PhaseTest.missing_frequency
#check Leech24.PhaseTest.strict_steps
#print axioms Leech24.PhaseTest.strict_steps
#check Leech24.PhaseTest.strict_torsion
#print axioms Leech24.PhaseTest.strict_torsion

-- Appendix I.3. Detecting each of the three sign errors
#check Leech24.PhaseTest.point_eval
#check Leech24.PhaseTest.shift_grid
#check Leech24.PhaseTest.normal_dual
#check Leech24.PhaseTest.primal_sum
#check Leech24.PhaseTest.test_normal
#check Leech24.PhaseTest.normal_total
#check Leech24.PhaseTest.split_product
#check Leech24.PhaseTest.rectangular
#check Leech24.PhaseTest.parity_sum
#check Leech24.PhaseTest.cutoff
#check Leech24.PhaseTest.enclose_total
#check Leech24.PhaseTest.separates
#print axioms Leech24.PhaseTest.separates
#check Leech24.PhaseTest.theta_nonzero
#check Leech24.PhaseTest.wrong_constant
#check Leech24.PhaseTest.wrong_shift
#check Leech24.PhaseTest.wrong_root
#check Leech24.PhaseTest.phase_diagnostic
#print axioms Leech24.PhaseTest.phase_diagnostic

-- Main text
#check Leech24.equation1
#check Leech24.Radial.density_range
#check Leech24.Tiling.bound
#check Leech24.Switch.Quad.equation4
#check Leech24.Switch.Quad.Tri.match_rows
#check Leech24.Switch.Quad.triangle
#check Leech24.Switch.Quad.equation5
#check Leech24.Switch.Quad.overlap
#check Leech24.Switch.Quad.negative_and_positive
#check Leech24.Switch.Quad.reverse_multiplicity
#check Leech24.Switch.equation7
#check Leech24.Radial.Transfer.at_nonneg
#check Leech24.Switch.equation8
#check Leech24.Laguerre.equation9
#check Leech24.Radial.Plan.cost
#check Leech24.Radial.Plan.total
#check Leech24.Radial.table1
#check Leech24.Extraction.DensityData.frame
#check Leech24.Extraction.shell_gap
#check Leech24.Extraction.Prepared.equation12
#check Leech24.Extraction.Columns.active_square
#check Leech24.Extraction.Prepared.equation13
#check Leech24.Extraction.extra_lower
#check Leech24.Extraction.extra_upper
#check Leech24.Extraction.Columns.frame_equation14
#check Leech24.Extraction.monotone14
#check Leech24.Extraction.endpoint14
#check Leech24.Extraction.Columns.no_extra
#check Leech24.Extraction.Prepared.equation15
#check Leech24.Extraction.Prepared.equation16
#check Leech24.Extraction.Prepared.equation18
#check Leech24.Projection.card_data
#check Leech24.Table.covers_every_parameter
#check Leech24.Representatives.equation21
#check Leech24.Intermediate.Choice.equation23
#check Leech24.Intermediate.Choice.equation24
#check Leech24.Intermediate.Choice.equation25
#check Leech24.Intermediate.Choice.equation26
#check Leech24.Radial.Spectrum.Valid.hasSum
#check Leech24.Radial.Spectrum.Valid.upper
#check Leech24.Auxiliary.Source.equation29
#check Leech24.Radial.tangent
#check Leech24.Radial.Slope.bound
#check Leech24.Radial.WindowFit.point
#check Leech24.Cert.PairData.Good
#check Leech24.Cert.PairData.Strict
#check Leech24.Radial.WindowFit.eq32
#check Leech24.Radial.LowerData.conclusion
#check Leech24.Radial.Spectrum.Valid.tail_le
#check Leech24.Radial.lower_data


-- Appendix A
#check Leech24.Angle.Diagram.D_nonneg
#check Leech24.Angle.Diagram.D_le
#check Leech24.Angle.Diagram.H₂_le
#check Leech24.Angle.Diagram.ea_δ
#check Leech24.Angle.Diagram.δ_H
#check Leech24.Dirichlet.v_formula
#check Leech24.Dirichlet.e_formula
#check Leech24.Angle.Diagram.vertex_A3
#check Leech24.Angle.Diagram.vertex_A4a
#check Leech24.Angle.Diagram.vertex_A4b
#check Leech24.Angle.Diagram.vertex_A5
#check Leech24.Angle.Diagram.edge_A6


-- Appendix B
#check Leech24.Frame.equation_B0
#check Leech24.Frame.ExactGrid.criterion
#check Leech24.Frame.ExactGrid.onto_lifts
#check Leech24.Frame.equation_B2
#check Leech24.Frame.OddData.capacity
#check Leech24.Frame.OddData.rate
#check Leech24.Frame.profile_count
#check Leech24.Frame.equation_B4
#check Leech24.Frame.stripe_upper
#check Leech24.Frame.equation_B5
#check Leech24.Frame.corrected_mean
#check Leech24.Frame.ExactGrid.projected_count
#check Leech24.Frame.ExactGrid.equation_B6
#check Leech24.Frame.effective_balance


-- Appendix C
#check Leech24.Hole.shell
#check Leech24.Cycles.cycle_shift
#check Leech24.Hole.displacement
#check Leech24.Hole.exterior_identity
#check Leech24.Hole.exterior_margin
#check Leech24.Cycles.Checked.large
#check Leech24.Cycles.Checked.solution
#check Leech24.Cycles.Checked.positive
#check Leech24.Cycles.Checked.no_cover
#check Leech24.Cycles.Checked.barrier
#check Leech24.Symmetry.equation_C6
#check Leech24.SpectrumGrid.mean_p7_3
#check Leech24.SpectrumGrid.mean_p9_18
#check Leech24.Rigidity.caps_of
#check Leech24.Rigidity.caps.single
#check Leech24.Rigidity.caps.other
#check Leech24.Rigidity.caps.mass
#check Leech24.Rigidity.EightBasis.signed
#check Leech24.Rigidity.Bottom.eq_C10
#check Leech24.Rigidity.Band.positive
#check Leech24.Rigidity.Band.eq_C11
#check Leech24.Rigidity.SectionBounds.cubic
#check Leech24.Rigidity.SectionBounds.upper
#check Leech24.Rigidity.SectionBounds.fourth
#check Leech24.Rigidity.small_det
#check Leech24.Rigidity.Strain.c14
#check Leech24.Rigidity.Strain.c15
#check Leech24.Rigidity.Charge.c16
#check Leech24.Rigidity.Charge.lift_c16
#check Leech24.Rigidity.Strain.choice


-- Appendix D
#check Leech24.Frame.GoodCode.equation_D1
#check Leech24.Frame.equation_D2
#check Leech24.Frame.Shell.equation_D3
#check Leech24.Design.Monomial.equation_D4


-- Appendix E
#check Leech24.HarmonicTheta.root_moment
#check Leech24.Cover.Grading.height_upper
#check Leech24.Cover.Grading.cox_upper


-- Appendix F
#check Leech24.Cycles.Checked.eq_F2
#check Leech24.Rigidity.Strain.eq_F3
#check Leech24.Rigidity.Bottom.eq_F4
#check Leech24.Simplex.eq_F8
#check Leech24.ExteriorBounds.Family.equation_F10
#check Leech24.ExteriorBounds.equation_F11
#check Leech24.ExteriorBounds.Family.equation_F12
#check Leech24.ExteriorBounds.Family.equation_F13
#check Leech24.Intrusion.one_axis
#check Leech24.Intrusion.OneAxis.eval
#check Leech24.Intrusion.OneAxis.self
#check Leech24.Intrusion.OneAxis.eq_F17


-- Appendix G
#check Leech24.Stability.eq_G1
#check Leech24.Extraction.Flexible.eq_G2
#check Leech24.Relaxed.eq_G3
#check Leech24.Lifted.weighted
#check Leech24.Lifted.edgeFactor
#check Leech24.Extraction.Flexible.Prepared.eq_G5
#check Leech24.Extraction.Flexible.Prepared.eq_G6
#check Leech24.Extraction.Flexible.Prepared.squares_le
#check Leech24.Stability.eq_G7


-- Appendix H
#check Leech24.Angle.Diagram.identity_H1
#check Leech24.Angle.Diagram.identity_H2
#check Leech24.Angle.Bernstein.signs_H3
#check Leech24.Angle.Diagram.identity_H5
#check Leech24.Switch.Quad.equation_H7
#check Leech24.Radial.Edge.equation_H8
#check Leech24.Radial.Edge.old
#check Leech24.Radial.Edge.enlarged
#check Leech24.Radial.Edge.edge_square
#check Leech24.Radial.Edge.edge_limit


-- Tables
#check Leech24.Cert.Density8.strict_signs
#check Leech24.Extraction.Prepared.cap_30_coarse
#check Leech24.Extraction.Prepared.cap_45
#check Leech24.Extraction.Prepared.cap_58
#check Leech24.Extraction.Prepared.cap_11
#check Leech24.Extraction.Prepared.cap_19
#check Leech24.Extraction.Prepared.cap_30
#check Leech24.Extraction.Prepared.cap_42
#check Leech24.Extraction.Prepared.cap_56
#check Leech24.Auxiliary.tab0
#check Leech24.Auxiliary.tab1
#check Leech24.Auxiliary.tab2
#check Leech24.Auxiliary.tab3
#check Leech24.Auxiliary.tab4
#check Leech24.Auxiliary.tab5
#check Leech24.Auxiliary.tab6
#check Leech24.Auxiliary.tab7
#check Leech24.Auxiliary.tab8
#check Leech24.Auxiliary.tab9
#check Leech24.Auxiliary.tab10
#check Leech24.Auxiliary.tab11
#check Leech24.Auxiliary.tab12
#check Leech24.Radial.Slope.first
#check Leech24.Radial.Slope.second
#check Leech24.Radial.Slope.third
#check Leech24.Radial.Slope.verified
#check Leech24.Table.rows
#check Leech24.Rows.Situation.rows
#check Leech24.Rows.comparison
#check Leech24.Table.all_gaps
#check Leech24.Table.least_gap_attained
#check Leech24.Table.gap_after_loss
#check Leech24.Shortened.originalRow
#check Leech24.Frame.maxDimension
#check Leech24.Frame.maxExterior
#check Leech24.Sections.cut
#check Leech24.Sections.Row
#check Leech24.Sections.IsDesign
#check Leech24.Sections.project
#check Leech24.Rigidity.Budget.table
#check Leech24.Rigidity.Mild.exact_table
#check Leech24.Rigidity.range10
#check Leech24.Rigidity.range18
#check Leech24.Rigidity.range_top
#check Leech24.Rigidity.charge10_ends
#check Leech24.Rigidity.charge18_ends
#check Leech24.Rigidity.Charge.Window.band
#check Leech24.Cycles.table_D1
#check Leech24.ExteriorBounds.constants7
#check Leech24.ExteriorBounds.constants9
#check Leech24.ExteriorBounds.constants25
#check Leech24.Intrusion.table7
#check Leech24.Intrusion.table9
#check Leech24.Intrusion.table25
#check Leech24.Angle.Bernstein.Plo_rounding
#check Leech24.Angle.Bernstein.Qlo_rounding
#check Leech24.Angle.Bernstein.Phi_rounding
#check Leech24.Angle.Bernstein.Qhi_rounding

-- All strict pair checks
#check Leech24.Cert.Density3.strict_signs
#check Leech24.Cert.Density4.strict_signs
#check Leech24.Cert.Density5.strict_signs
#check Leech24.Cert.Density6.strict_signs
#check Leech24.Cert.Density7.strict_signs
#check Leech24.Cert.Theta1.strict_signs
#check Leech24.Cert.Theta2.strict_signs
#check Leech24.Cert.Theta3.strict_signs
#check Leech24.Cert.Theta4.strict_signs
#check Leech24.Cert.Theta5.strict_signs
#check Leech24.Cert.Theta6.strict_signs
#check Leech24.Cert.Theta7.strict_signs
#check Leech24.Cert.Theta8.strict_signs
#check Leech24.Cert.Theta9.strict_signs
#check Leech24.Cert.Theta10.strict_signs
#check Leech24.Cert.Theta11.strict_signs
#check Leech24.Cert.Theta12.strict_signs
#check Leech24.Cert.Lower1.strict_signs
#check Leech24.Cert.Lower2.strict_signs
#check Leech24.Cert.Lower3.strict_signs
#check Leech24.Cert.Lower4.strict_signs
#check Leech24.Cert.Lower5.strict_signs
#check Leech24.Cert.Lower6.strict_signs
#check Leech24.Cert.Lower7.strict_signs
#check Leech24.Cert.Lower8.strict_signs
#check Leech24.Cert.Lower9.strict_signs
#check Leech24.Cert.Lower10.strict_signs
#check Leech24.Cert.Lower11.strict_signs
#check Leech24.Cert.Lower12.strict_signs
#check Leech24.Cert.Lower13.strict_signs
#check Leech24.Cert.Lower14.strict_signs

/-!
## Which project declarations occur in the two proofs?

Count declaration names visited by Lean's dependency traversal starting at
the two coordinate statements with proofs. Attribute each name to the first
project module defining it, in the order in which modules were imported.
The counts include generated declarations. This is a syntactic dependency
report. In particular, reaching a lemma does not prove that it is necessary.
-/

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let (_, sa) := ((CollectAxioms.collect ``Leech24.Specification.theorem_A).run env).run {}
  let (_, sb) := ((CollectAxioms.collect ``Leech24.Specification.theorem_B).run env).run {}
  let mut seen : NameSet := {}
  let mut ma := 0
  let mut mb := 0
  let mut mu := 0
  let mut a := 0
  let mut b := 0
  let mut u := 0
  let mut rows := ""
  for idx in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[idx]!
    if !(`Leech24).isPrefixOf name || name == `Leech24 then continue
    let mut n := 0
    let mut ca := 0
    let mut cb := 0
    let mut cu := 0
    for ci in env.header.moduleData[idx]!.constants do
      if seen.contains ci.name then continue
      seen := seen.insert ci.name
      n := n + 1
      let da := sa.visited.contains ci.name
      let db := sb.visited.contains ci.name
      if da then ca := ca + 1
      if db then cb := cb + 1
      if da || db then cu := cu + 1
    if ca != 0 then ma := ma + 1
    if cb != 0 then mb := mb + 1
    if cu != 0 then mu := mu + 1
    a := a + ca
    b := b + cb
    u := u + cu
    rows := rows ++ s!"Trace {name} {n} {ca} {cb} {cu}\n"
  unless a > 0 && b > 0 do throwError "Missing a main theorem."
  logInfo m!"Trace columns: module, distinct names, A, B, union.\n{rows}Trace totals A {ma} {a}, B {mb} {b}, union {mu} {u}."
