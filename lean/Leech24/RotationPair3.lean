import Leech24.RotationTally

/-!
# Checking the rotated profiles of weights 18 and 20
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem changed18 : byWeight 18 = 4708 := by decide +kernel
theorem changed20 : byWeight 20 = 3312 := by decide +kernel

end Leech24.Comparison
