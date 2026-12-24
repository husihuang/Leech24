import Leech24.RotationTally

/-!
# Checking the rotated profiles of weights 0 and 8
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem changed0 : byWeight 0 = 0 := by decide +kernel
theorem changed8 : byWeight 8 = 3732 := by decide +kernel

end Leech24.Comparison
