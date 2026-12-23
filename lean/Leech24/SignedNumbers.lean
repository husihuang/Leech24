import Leech24.SignedSlacks

/-!
# Exact integer data for both examples of Section C.2.3
-/
namespace Leech24.SignedWeights
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Frame.Standard Cycles Finset Rigidity Extraction ExteriorBounds
open Real (sqrt)
variable {n r k : ℕ} [NeZero n] [NeZero r]
  {x y z d e : Space} {P : Space ≃L[ℝ] Space}
  {H : Hole Standard.Λ (Fin r) (Fin n)}
  {s t u p l : ℝ}

open Intrusion Frame.Shell
variable {S : Strain P} {j : Fin r → Fin n} {a : Fin r} {i : Fin n}

open Matrix
open scoped Matrix

def position7 : Fin 4 → Fin 7 := ![0,0,2,0]
def position9 : Fin 3 → Fin 9 := ![0,1,1]

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

theorem exact7 : Exact hole7 firstNum7 position7 163 := by decide +kernel
theorem exact9 : Exact hole9 firstNum9 position9 339 := by decide +kernel
theorem coordinate7 : offsetSq hole7 firstNum7 = 1 := by decide +kernel
theorem coordinate9 : offsetSq hole9 firstNum9 = 100 := by decide +kernel

theorem ExampleMap.distance7 (h : ExampleMap P) :
    distanceSq P (P (preimage 7 first7)) first7 = 120878065593/61048537088 := by
  have he : (first7 2)^2 = (offsetSq hole7 firstNum7:ℝ) / (8*7^2) := by
    simpa only [Nat.cast_ofNat] using offset_sq hole7 firstNum7
  rw [h.distance,level7.2,he,coordinate7]
  norm_num [distFormula,scale,sqRadius]

theorem ExampleMap.distance9 (h : ExampleMap P) :
    distanceSq P (P (preimage 9 first9)) first9 = 15407505103/8409747456 := by
  have he : (first9 2)^2 = (offsetSq hole9 firstNum9:ℝ) / (8*9^2) := by
    simpa only [Nat.cast_ofNat] using offset_sq hole9 firstNum9
  rw [h.distance,level9.2,he,coordinate9]
  norm_num [distFormula,scale,sqRadius]

end
end Leech24.SignedWeights
