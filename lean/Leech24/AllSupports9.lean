import Leech24.SupportAtlas

/-!
# Support certificates for the cycle of length 9
-/
namespace Leech24.Cycles
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Frame.Standard Finset
variable {r n : ℕ} [NeZero n] {i j k : Fin n} {g f : Fin n → ℝ}

open Matrix
open scoped Matrix
namespace Support9

set_option maxRecDepth 50000
set_option maxHeartbeats 14000000

def rays : List (Fin 9 → ℤ) := [
  ![0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,12],
  ![0,0,0,0,0,0,0,12,12],
  ![0,0,0,0,0,0,12,6,12],
  ![0,0,0,0,0,0,12,36,12],
  ![0,0,0,0,0,12,0,0,12],
  ![0,0,0,0,0,12,18,36,12],
  ![0,0,0,0,0,12,36,36,12],
  ![0,0,0,0,12,0,0,0,12],
  ![0,0,0,0,12,0,0,12,12],
  ![0,0,0,0,12,8,16,36,12],
  ![0,0,0,0,12,36,30,36,12],
  ![0,0,0,0,12,36,72,36,12],
  ![0,0,0,12,0,0,0,12,12],
  ![0,0,0,12,0,0,12,6,12],
  ![0,0,0,12,0,0,12,36,12],
  ![0,0,0,12,12,0,0,12,12],
  ![0,0,0,12,20,40,72,36,12],
  ![0,0,0,12,36,24,24,36,12],
  ![0,0,0,12,36,48,72,36,12],
  ![0,0,0,12,36,72,72,36,12],
  ![0,0,12,0,0,12,0,0,12],
  ![0,0,12,0,0,12,18,36,12],
  ![0,0,12,0,0,12,36,36,12],
  ![0,0,12,6,12,0,0,12,12],
  ![0,0,12,9,18,39,72,36,12],
  ![0,0,12,12,0,0,12,36,12],
  ![0,0,12,36,18,12,18,36,12],
  ![0,0,12,36,36,48,72,36,12],
  ![0,0,12,36,72,66,72,36,12],
  ![0,0,12,36,72,120,72,36,12]]

def cuts : List (Fin 9 → ℤ) := [
  ![1,1,1,1,1,1,1,1,1],
  ![0,-1,-2,-3,0,3,3,2,1],
  ![0,-1,-2,-1,0,1,2,2,1],
  ![0,-1,-2,0,0,0,2,2,1],
  ![0,-1,0,0,0,0,1,1,1],
  ![0,-1,0,0,-1,0,1,1,1],
  ![0,-1,-2,0,2,0,0,2,1],
  ![0,-1,0,1,0,-1,0,1,1],
  ![0,-1,0,0,0,0,0,1,1],
  ![0,0,0,0,0,0,0,1,1],
  ![0,0,0,0,1,0,-1,0,1],
  ![0,0,0,0,0,0,0,0,1]]

theorem valid : ∀ z ∈ rays, Gate z := by decide +kernel
theorem pos : ∀ t ∈ cuts, 0 < ∑ i, t i := by decide +kernel
theorem covers : allBits rays cuts = full (2*9) := by decide +kernel

end Support9

def atlas9 : Atlas 9 where
  rays := Support9.rays
  cuts := Support9.cuts
  valid := Support9.valid
  pos := Support9.pos
  covers := Support9.covers

end
end Leech24.Cycles
