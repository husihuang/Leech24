import Leech24.SeriesIntegral

/-!
# Rational enclosure at dimension 24 and exponent 12
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}

set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
theorem bound0 :
    (16476662129:ℚ)/10^7 ≤ numeric 24 (12) (1/2) 66 0 ∧
    numeric 24 (12) (1/2) 66 6 ≤ (16476662130:ℚ)/10^7 := by
  decide +kernel

end
end Leech24.Dirichlet
