import Leech24.SupportAtlas

/-!
# Support certificates for the cycle of length 7
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

open Matrix
open scoped Matrix
namespace Support7

set_option maxRecDepth 50000
set_option maxHeartbeats 14000000

def rays : List (Fin 7 → ℤ) := [
  ![0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,12],
  ![0,0,0,0,0,12,12],
  ![0,0,0,0,12,6,12],
  ![0,0,0,0,12,36,12],
  ![0,0,0,12,0,0,12],
  ![0,0,0,12,18,36,12],
  ![0,0,0,12,36,36,12],
  ![0,0,12,0,0,12,12],
  ![0,0,12,8,16,36,12],
  ![0,0,12,36,30,36,12],
  ![0,0,12,36,72,36,12]]

def cuts : List (Fin 7 → ℤ) := [
  ![1,1,1,1,1,1,1],
  ![0,-1,-2,0,2,2,1],
  ![0,-1,0,0,0,1,1],
  ![0,0,0,0,0,1,1],
  ![0,-1,0,1,0,0,1],
  ![0,0,0,0,0,0,1]]

theorem valid : ∀ z ∈ rays, Gate z := by decide +kernel
theorem pos : ∀ t ∈ cuts, 0 < ∑ i, t i := by decide +kernel
theorem covers : allBits rays cuts = full (2*7) := by decide +kernel

end Support7

def atlas7 : Atlas 7 where
  rays := Support7.rays
  cuts := Support7.cuts
  valid := Support7.valid
  pos := Support7.pos
  covers := Support7.covers

end
end Leech24.Cycles
