import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 24
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs24 : test7 24 allInputs = 650 := by decide +kernel
theorem short24 : test7 24 isShort = 173 := by decide +kernel
theorem missed24 : test7 24 isMissing = 15 := by decide +kernel

end Leech24.Comparison
