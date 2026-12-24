import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 12
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs12 : test7 12 allInputs = 16562 := by decide +kernel
theorem short12 : test7 12 isShort = 1151 := by decide +kernel
theorem missed12 : test7 12 isMissing = 454 := by decide +kernel

end Leech24.Comparison
