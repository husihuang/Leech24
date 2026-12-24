import Leech24.RotationTally

/-!
# Checking the rotated profiles of weights 14 and 16
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem changed14 : byWeight 14 = 5794 := by decide +kernel
theorem changed16 : byWeight 16 = 5644 := by decide +kernel

end Leech24.Comparison
