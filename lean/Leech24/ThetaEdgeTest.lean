import Leech24.ThetaEdge
import Leech24.RowTheta0

/-!
# The sole extra positive-coefficient interval in the theta comparison
-/
namespace Leech24.Cert.Theta0
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Radial Auxiliary

set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 26000

theorem endTest : single data 3648 (formula.exps formula.z)
    ⟨true,formula.high,formula.endPoint⟩ = true := by decide +kernel

theorem extended : formula.Extended data := by
  apply regions.extend_test
  apply Recipe.segment_of_range (w := 3648) (cs := [formula.endPoint])
  rw [rangeTest,Bool.and_eq_true]
  exact ⟨by decide +kernel,cons_chain endTest
    (chain_nil (v := formula.endPoint) (by decide +kernel))⟩

end
end Leech24.Cert.Theta0
