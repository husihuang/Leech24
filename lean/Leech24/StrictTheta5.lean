import Leech24.StrictPairs
import Leech24.PairTheta5

/-!
# Strict signs for the theta 5 polynomial pair
-/
namespace Leech24.Cert.Theta5
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 16000

theorem strict_signs : data.Strict 38 (8/5) 1 :=
  PairData.strict_of_test valid.toValid (w := 2643) (lp := primalCuts) (lh := dualCuts)
    (by decide +kernel)

end
end Leech24.Cert.Theta5
