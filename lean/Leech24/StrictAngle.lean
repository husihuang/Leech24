import Leech24.StrictPairs
import Leech24.PairAngle

/-!
# Strict signs for the angle polynomial pair
-/
namespace Leech24.Cert.Angle
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 16000

theorem strict_signs : data.Strict 4 0 0 :=
  PairData.strict_of_test valid.toValid (w := 4908) (lp := primalCuts) (lh := dualCuts)
    (by decide +kernel)

end
end Leech24.Cert.Angle
