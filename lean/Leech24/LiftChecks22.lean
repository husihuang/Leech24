import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 22
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs22 : test7 22 allInputs = 3312 := by decide +kernel
theorem short22 : test7 22 isShort = 806 := by decide +kernel
theorem missed22 : test7 22 isMissing = 68 := by decide +kernel

end Leech24.Comparison
