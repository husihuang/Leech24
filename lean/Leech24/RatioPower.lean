import Leech24.RatioPoint

/-!
# From the ratio V over U to the real powers in the edge integral
-/
namespace Leech24.Lifted
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Angle Real
variable {x s : ℝ}

def funF (x : ℝ) := edgeV x ^ (p+1) / edgeU x ^ p

theorem funF_nonneg (hl : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ funF x := by
  have hv : 0 < edgeV x := by linarith only [(Bernstein.signs_H3 hl hu).2.1]
  exact div_nonneg (rpow_nonneg hv.le _) (rpow_nonneg (edgeU_pos hl).le _)

theorem funF_sq (hl : 0 ≤ x) (hu : x ≤ 1) :
    funF x ^ 2 = edgeU x ^ 2 * (edgeV x / edgeU x) ^ 25 := by
  have hv : 0 < edgeV x := by linarith only [(Bernstein.signs_H3 hl hu).2.1]
  have hp := edgeU_pos hl
  rw [funF,div_pow,← Real.rpow_mul_natCast hv.le,← Real.rpow_mul_natCast hp.le]
  norm_num [p]
  field_simp

theorem regularized (hl : 0 ≤ x) (hu : x ≤ 0.84) :
    fac^12/1.001 * funF (x/fac) ≤ funF x := by
  have hle : x/fac ≤ x := div_le_self hl fac_ge
  have h₀ : 0 ≤ x/fac := div_nonneg hl fac_pos.le
  have h₁ : x ≤ 1 := by linarith
  have hv : 0 < edgeV (x/fac) := by
    linarith only [(Bernstein.signs_H3 h₀ (hle.trans h₁)).2.1]
  have hr : edgeV (x/fac) / edgeU (x/fac) ≤ 1.000066 * (edgeV x / edgeU x) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (edgeU_pos h₀) (edgeU_pos hl)]
    exact compare hl hu
  have hs : edgeU (x/fac) ≤ edgeU x := by
    rw [edgeU_linear,edgeU_linear]
    unfold a; linarith
  have hd := pow_le_pow_left₀ (div_pos hv (edgeU_pos h₀)).le hr 25
  have hn := mul_le_mul (pow_le_pow_left₀ (edgeU_pos h₀).le hs 2)
    hd (by have := edgeU_pos h₀; positivity) (sq_nonneg _)
  rw [mul_pow (1.000066:ℝ)] at hn
  apply le_of_sq_le_sq _ (funF_nonneg hl h₁)
  rw [mul_pow,funF_sq h₀ (hle.trans h₁)]
  apply le_trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _))
  rw [show (fac^12/1.001)^2 * (edgeU x^2 * (1.000066^25 * (edgeV x / edgeU x)^25)) =
      ((fac^12/1.001)^2 * 1.000066^25) * funF x^2 by rw [funF_sq hl h₁]; ring]
  exact mul_le_of_le_one_left (sq_nonneg _) (by norm_num [fac])

theorem tail_power (hl : 0.839 ≤ x) (hu : x ≤ 1) : funF x ≤ 0.000000011 := by
  have hp : 0 ≤ x := by linarith
  have hs : edgeU x ≤ 17 := by rw [edgeU_linear]; unfold u₀ m a; linarith
  have hv : 0 < edgeV x := by linarith only [(Bernstein.signs_H3 hp hu).2.1]
  have hr := (div_le_iff₀ (edgeU_pos hp)).mpr (small_tail hl hu)
  have hh := div_pos hv (edgeU_pos hp)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [funF_sq hp hu]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (edgeU_pos hp).le hs 2)
    (pow_le_pow_left₀ hh.le hr 25) (by positivity) (by norm_num))
  norm_num

end
end Leech24.Lifted
