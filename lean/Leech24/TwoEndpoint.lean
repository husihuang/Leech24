import Leech24.TraceRank
import Leech24.IntegralGrid

/-!
# A rational two-endpoint proof of the final inequality in the frame test
-/
namespace Leech24.Extraction
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame
variable {s t u v X Y Z z w D : ℝ}

def G (Y w : ℝ) := 521/1000*Y^2 - 189/1000*Y - 406/1000 + 888/100*w

def P (Y w : ℝ) := 1765/1000*Y - 1732/1000 + 213/10*w

theorem quadratic_test (hw : 0 ≤ w) (hu : w ≤ 365/10000) (Y : ℝ) :
    G Y w < P Y w ^ 2 := by
  have hh := mul_nonneg hw (sub_nonneg.mpr hu)
  have hs := sq_nonneg (2*((1765/1000:ℝ)^2-521/1000)*Y +
    2*(1765/1000)*(-1732/1000+213/10*w) + 189/1000)
  unfold G P
  linarith only [hh,hs,hu,hw]

theorem strict_test (hY : 0 ≤ Y) (hw : 0 ≤ w) (hu : w ≤ 365/10000) :
    G Y w < max (P Y w) 0 ^ 2 := by
  rcases le_total 0 (P Y w) with he | he
  · rw [max_eq_left he]
    exact quadratic_test hw hu Y
  rw [max_eq_right he,zero_pow (by decide : 2 ≠ 0)]
  let y := (1732 - 21300*w)/1765
  have hm : P y w = 0 := by unfold P y; ring
  have hi := quadratic_test hw hu y
  rw [hm,zero_pow (by decide : 2 ≠ 0)] at hi
  have hl : Y ≤ y := by unfold P at he hm; linarith only [he,hm]
  have ho : G 0 w < 0 := by unfold G; linarith
  unfold G at *
  rcases le_total (Y+y) (189/521) with hs | hs
  · nlinarith only [ho,hY,hl,hs]
  nlinarith only [hi,hl,hs]

end
end Leech24.Extraction
