import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 14
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs14 : test7 14 allInputs = 15840 := by decide +kernel
theorem short14 : test7 14 isShort = 1386 := by decide +kernel
theorem missed14 : test7 14 isMissing = 471 := by decide +kernel

end Leech24.Comparison
