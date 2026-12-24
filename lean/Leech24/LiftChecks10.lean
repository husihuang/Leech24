import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 10
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs10 : test7 10 allInputs = 15840 := by decide +kernel
theorem short10 : test7 10 isShort = 1008 := by decide +kernel
theorem missed10 : test7 10 isMissing = 349 := by decide +kernel

end Leech24.Comparison
