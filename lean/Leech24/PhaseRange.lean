import Leech24.PhaseDisks

/-!
# The entries used by the twenty-four coordinates
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem listed : ∀ (x : X) (i : Ax), (level i,num x i) ∈ keys := by
  decide +kernel

end
end Leech24.PhaseTest
