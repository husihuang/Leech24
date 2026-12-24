import Leech24.ComparisonKernel

/-!
# Verification for the order-seven inputs at weight 8
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem inputs8 : test7 8 allInputs = 13770 := by decide +kernel
theorem short8 : test7 8 isShort = 778 := by decide +kernel
theorem missed8 : test7 8 isMissing = 317 := by decide +kernel

end Leech24.Comparison
