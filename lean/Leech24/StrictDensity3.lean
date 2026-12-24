import Leech24.StrictPairs
import Leech24.PairDensity3

/-!
# Strict signs for the density 3 polynomial pair
-/
namespace Leech24.Cert.Density3
noncomputable section

set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 16000

theorem strict_signs : data.Strict 10 (64/25) 0 :=
  PairData.strict_of_test valid.toValid (w := 4512) (lp := primalCuts) (lh := dualCuts)
    (by decide +kernel)

end
end Leech24.Cert.Density3
