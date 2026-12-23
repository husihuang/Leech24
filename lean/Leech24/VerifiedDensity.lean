import Leech24.AngleCriterion
import Leech24.AngleBands

/-!
# The analytic density estimates and the reduction to the global angle bound
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Intermediate Extraction Angle
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem upper_edge_mass (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    edgeMass L ≤ 2.385693 - rho L*2.006623 :=
  angle_criterion Cert.Angle.valid Cert.Angle.verified Cert.Angle.at_zero hm hc

theorem density_range (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (ha : AngleBound L) :
    0.85045 < rho L ∧ rho L < 1.005699 := by
  refine ⟨(reciprocal_lower ha (upper_edge_mass hm hc)).2,?_⟩
  have hu := Cert.Elementary.density_upper hm hc
  norm_num at hu ⊢
  exact hu

theorem density_data (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (ha : AngleBound L) : DensityData L (rho L) :=
  table1 hm hc (by linarith only [(density_range hm hc ha).1])

theorem frame_alternative (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2)
    (ha : AngleBound L) :
    SmallImage L ∨ ∃ s, ∃ e : Decomposition L s, ∃ d ℓ, e.Small d ℓ :=
  alternatives hm hc (density_data hm hc ha)

end
end Leech24.Radial
