import Leech24.ComparisonKernel

/-!
# The 2280 cases at order three
-/
namespace Leech24.Comparison
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

theorem third :
    count3 allInputs = 2280 ∧ count3 isShort = 244 ∧ count3 isMissing = 3 := by
  decide +kernel

end Leech24.Comparison
