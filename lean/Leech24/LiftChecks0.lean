import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 0
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs0 : test7 0 allInputs = 325 := by decide +kernel
theorem short0 : test7 0 isShort = 21 := by decide +kernel
theorem missed0 : test7 0 isMissing = 8 := by decide +kernel

end Leech24.Comparison
