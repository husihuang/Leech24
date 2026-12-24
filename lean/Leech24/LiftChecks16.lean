import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 16
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs16 : test7 16 allInputs = 13770 := by decide +kernel
theorem short16 : test7 16 isShort = 1462 := by decide +kernel
theorem missed16 : test7 16 isMissing = 548 := by decide +kernel

end Leech24.Comparison
