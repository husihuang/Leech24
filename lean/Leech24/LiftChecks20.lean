import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 20
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs20 : test7 20 allInputs = 6930 := by decide +kernel
theorem short20 : test7 20 isShort = 1291 := by decide +kernel
theorem missed20 : test7 20 isMissing = 276 := by decide +kernel

end Leech24.Comparison
