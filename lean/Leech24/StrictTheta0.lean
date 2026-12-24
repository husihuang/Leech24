import Leech24.StrictPairs
import Leech24.PairTheta0

/-!
# Strict signs for the theta 0 polynomial pair
-/
namespace Leech24.Cert.Theta0
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 16000

theorem strict_signs : data.Strict 38 (32/25) 1 :=
  PairData.strict_of_test valid.toValid (w := 2747) (lp := primalCuts) (lh := dualCuts)
    (by decide +kernel)

end
end Leech24.Cert.Theta0
