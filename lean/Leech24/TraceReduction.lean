import Leech24.Equation2
import Leech24.FullComparison

/-!
# Reduction of the packing and covering problem to deformations with small trace
-/
namespace Leech24.Packing
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Intermediate Extraction Radial
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]

theorem density (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    0.85045 < rho L ∧ rho L < 1.005699 :=
  density_range hm hc (Tiling.bound hm hc)

theorem small_image (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    SmallImage L :=
  Rows.recognition hm hc (Tiling.bound hm hc)

theorem reduction (hm : MinSq (L : Set Space) 4) (hc : CoversSq (L : Set Space) 2) :
    ∃ T : Space ≃L[ℝ] Space, (∀ x, x ∈ Standard.Λ ↔ T x ∈ L) ∧
      traceH T.toLinearMap < 0.735 ∧ 0.85045 < rho L := by
  obtain ⟨T,ht,he⟩ := small_image hm hc
  exact ⟨T,ht,by linarith,(density hm hc).1⟩

end
end Leech24.Packing
