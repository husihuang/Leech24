import Leech24.ComparisonRow
import Leech24.LowerBound0
import Leech24.RowTheta0
import Leech24.RowTheta1

/-!
# Both estimates for row 1 of Table 6
-/
namespace Leech24.Rows
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Intermediate Extraction Radial Auxiliary Cert
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
  {s : ℝ} {e : Decomposition L s} {C : BCode} {n ℓ : ℕ}

set_option maxRecDepth 22000 in
set_option maxHeartbeats 2400000 in
theorem part0 (a : Situation e n ℓ C) :
    Solved L (n+ℓ) s ⟨0,8,0,80,14193,13600⟩ := by
  rintro ⟨hm,hM,hl,hu⟩
  norm_num at hm hM hl hu
  refine ⟨Lower0.tones,Lower0.valid_tones,
    Lower0.lower_bound a.min a.cover a.angle
      (narrow a.chosen.small.gap (by linarith only [hl])),?_⟩
  change Spectrum.value Lower0.tones L / rho L ≤ 13600/100000
  have he := a.chosen.small.even
  have hj : n+ℓ = 0 ∨ n+ℓ = 2 ∨ n+ℓ = 4 ∨ n+ℓ = 6 ∨ n+ℓ = 8 := by omega
  rcases hj with h|h|h|h|h
  · exact (Isotropic.upper a.chosen (a.atIndex h) h Lower0.valid_tones Theta0.regions
      (by decide +kernel)).le
  · exact (Isotropic.upper a.chosen (a.atIndex h) h Lower0.valid_tones Theta0.regions
      (by decide +kernel)).le
  · exact (Isotropic.upper a.chosen (a.atIndex h) h Lower0.valid_tones Theta0.regions
      (by decide +kernel)).le
  · exact (Isotropic.upper a.chosen (a.atIndex h) h Lower0.valid_tones Theta1.regions
      (by decide +kernel)).le
  · exact (Isotropic.upper a.chosen (a.atIndex h) h Lower0.valid_tones Theta1.regions
      (by decide +kernel)).le

end
end Leech24.Rows
