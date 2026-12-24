import Leech24.RotationTally

/-!
# Checking the rotated profiles of weights 10 and 12
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem changed10 : byWeight 10 = 4682 := by decide +kernel
theorem changed12 : byWeight 12 = 5508 := by decide +kernel

end Leech24.Comparison
