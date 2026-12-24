import Leech24.RotationTally

/-!
# Checking the rotated profiles of weights 22 and 24
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem changed22 : byWeight 22 = 1648 := by decide +kernel
theorem changed24 : byWeight 24 = 340 := by decide +kernel

end Leech24.Comparison
