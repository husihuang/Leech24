import Leech24.ExtraColumn

/-!
# The endpoint penalty at the relaxed facet height
-/
namespace Leech24.Extraction.Flexible
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame
variable {s t u v X Y Z z w D : ℝ}

def P (Y w : ℝ) := 17649/10000*Y - 1732/1000 + 213/10*w

theorem quadratic_test (hw : 0 ≤ w) (hu : w ≤ 365/10000) (Y : ℝ) :
    G Y w < P Y w ^ 2 := by
  have hh := mul_nonneg hw (sub_nonneg.mpr hu)
  have hs := sq_nonneg (2*((17649/10000:ℝ)^2-521/1000)*Y +
    2*(17649/10000)*(-1732/1000+213/10*w) + 189/1000)
  unfold G P
  linarith only [hh,hs,hu,hw]

theorem strict_test (hY : 0 ≤ Y) (hw : 0 ≤ w) (hu : w ≤ 365/10000) :
    G Y w < max (P Y w) 0 ^ 2 := by
  rcases le_total 0 (P Y w) with he | he
  · rw [max_eq_left he]
    exact quadratic_test hw hu Y
  rw [max_eq_right he,zero_pow (by decide : 2 ≠ 0)]
  let y := (17320 - 213000*w)/17649
  have hm : P y w = 0 := by unfold P y; ring
  have hi := quadratic_test hw hu y
  rw [hm,zero_pow (by decide : 2 ≠ 0)] at hi
  have hl : Y ≤ y := by unfold P at he hm; linarith only [he,hm]
  have ho : G 0 w < 0 := by unfold G; linarith
  unfold G at *
  rcases le_total (Y+y) (189/521) with hs | hs
  · nlinarith only [ho,hY,hl,hs]
  nlinarith only [hi,hl,hs]

theorem extra_range (hz : 0 ≤ z) (hu : z ≤ 0.210014) :
    0.3057 ≤ extra z ∧ extra z ≤ 37/100 := by
  unfold extra
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr; linarith
  apply (div_le_iff₀ (by positivity)).mpr; linarith

theorem extra_cross (hz : 0 ≤ z) (hu : z ≤ 0.210014) :
    2*extra z*z*(1-z) ≤ 102/1000 := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+z by positivity)
  have he := congrArg (fun a : ℝ => 2*a*z*(1-z)) (extra_mul hz)
  dsimp at he
  nlinarith only [he,hu,sq_nonneg (z-0.210014)]

theorem loss_bounds (hz : 0 ≤ z) (hu : z ≤ 0.210014) :
    0 ≤ loss z ∧ loss z ≤ 365/10000 := by
  unfold loss
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_nonneg hz (sub_nonneg.mpr hu)]

theorem largest_y (hz : 0 ≤ z) (hu : z ≤ 0.210014) : z/(1+2*z) ≤ 148/1000 := by
  apply (div_le_iff₀ (by positivity)).mpr; linarith

theorem largest_square (hz : 0 ≤ z) (hu : z ≤ 0.210014) :
    0.8521 * loss z ≤ z^2/(1+2*z) := by
  have hh : 0.8521*(1+2*z) ≤ 1+z := by linarith
  unfold loss
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg z)]

end
end Leech24.Extraction.Flexible
