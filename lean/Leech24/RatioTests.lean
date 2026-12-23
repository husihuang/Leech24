import Leech24.RatioForms

/-!
# The two breakpoints and the small angular tail
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Angle Radial Radial.Edge Cert
variable {x : ℝ} {l h : ℚ} {A B : Coefs}

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

theorem left_test : interval 0 (1/12) (gForm VL VL) = true := by decide +kernel
theorem mid_test : interval (1/12) (80001/960000) (gForm VR VL) = true := by decide +kernel
theorem right_test : interval (80001/960000) (21/25) (gForm VR VR) = true := by decide +kernel
theorem tail_test : interval (839/1000) 1 hForm = true := by decide +kernel

end
end Leech24.Lifted
