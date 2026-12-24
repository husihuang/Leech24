import Leech24.StrictPairs
import Leech24.PairDensity6

/-!
# Strict signs for the density 6 polynomial pair
-/
namespace Leech24.Cert.Density6
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 16000

theorem strict_signs : data.Strict 10 (64/25) 0 :=
  PairData.strict_of_test valid.toValid (w := 4568) (lp := primalCuts) (lh := dualCuts)
    (by decide +kernel)

end
end Leech24.Cert.Density6
