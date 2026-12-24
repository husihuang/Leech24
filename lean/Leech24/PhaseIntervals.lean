import Leech24.PhaseTotalDisk

/-!
# Disjoint intervals for the three real projections
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem bound0 : bounded 0 (-9) (-8) = true := by decide +kernel
theorem bound1 : bounded 1 (-2) (-1) = true := by decide +kernel
theorem bound2 : bounded 2 3 4 = true := by decide +kernel

end
end Leech24.PhaseTest
