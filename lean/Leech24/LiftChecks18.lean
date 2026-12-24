import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 18
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs18 : test7 18 allInputs = 10640 := by decide +kernel
theorem short18 : test7 18 isShort = 1542 := by decide +kernel
theorem missed18 : test7 18 isMissing = 432 := by decide +kernel

end Leech24.Comparison
