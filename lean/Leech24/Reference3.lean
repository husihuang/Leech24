import Leech24.SeriesIntegral

/-!
# Rational enclosure at dimension 23 and exponent 25/2
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}

set_option maxRecDepth 24000
set_option maxHeartbeats 24000000
theorem bound3 :
    (1408718245653:ℚ)/10^7 ≤ numeric 23 (25/2) (2/3) 106 0 ∧
    numeric 23 (25/2) (2/3) 106 6 ≤ (1408718245660:ℚ)/10^7 := by
  decide +kernel

end
end Leech24.Dirichlet
