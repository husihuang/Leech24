import Leech24.VertexPolynomial

/-!
# From the exact quartic to the pointwise logarithmic estimate

All denominators are cleared with certified signs. The proof avoids
division by the deviation, so the regular edge is included.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Vertex
open LogBounds
variable {x μ : ℝ}

theorem quad_identity {z : ℝ} (hz : -1 < z) :
    (1+z/3)*(1+7*z/9)*quadWeight z = ((1+7*z/9)+3*(1+z/3))/8 := by
  have h1 : 0 < 3+z := by linarith
  have h2 : 0 < 9+7*z := by linarith
  unfold quadWeight
  generalize he : 9 + 7*z = t at *
  field_simp
  rw [← he]
  ring

theorem Y_identity (hx : 0 ≤ x) : (1+z x) * Y x = z x :=
  mul_div_cancel₀ _ (by linarith [z_pos hx] : 1+z x ≠ 0)

def rationalΦ (μ x : ℝ) :=
  z x ^ 2 * quadWeight (z x) + c₁ μ * β x * Y x + c₂ μ * Y x ^ 2

theorem rational_lower (μ : ℝ) (hx : 0 ≤ x) : rationalΦ μ x ≤ Φ μ x := by
  unfold rationalΦ Φ
  linarith [quad_lower (z_pos hx)]

theorem rational_eq (μ : ℝ) (hx : 0 ≤ x) :
    factor (z x) * rationalΦ μ x = C^2 * shift x ^ 2 * polyCore μ (z x) := by
  have hy := Y_identity hx
  have hq := quad_identity (z_pos hx)
  have h₂ : (1+z x)^2 * Y x ^ 2 = z x ^ 2 := by rw [← mul_pow,hy]
  have h₃ : (1+z x)^2 * rationalΦ μ x =
      (1+z x)^2 * z x ^ 2 * quadWeight (z x) +
      c₁ μ * β x * (1+z x) * z x + c₂ μ * z x^2 := by
    unfold rationalΦ
    linear_combination c₁ μ * β x * (1+z x) * hy + c₂ μ * h₂
  rw [factor]
  calc
    _ = (1+7*z x/9)*(1+z x/3)*((1+z x)^2 * rationalΦ μ x) := by ring
    _ = _ := by
      rw [h₃]
      have he : z x = K*C*shift x := by unfold z β; ring
      unfold polyCore
      rw [he] at hq ⊢
      unfold β
      linear_combination (1+K*C*shift x)^2 * (K*C*shift x)^2 * hq

theorem phi_lower (h : Good μ) (hx : 0 ≤ x) : edgeE x ≤ 24 * Φ μ x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rational_lower μ hx) (by norm_num))
  rw [edgeE, div_le_iff₀ (by positivity : 0 < 1+0.56*x)]
  apply le_of_mul_le_mul_left _ (factor_pos hx)
  have hp := mul_nonneg (polynomial_pos h hx).le (sq_nonneg (shift x))
  unfold polynomial at hp
  have he := rational_eq μ hx
  linear_combination hp - 24 * (1+0.56*x) * he

end Vertex

end
end Leech24.Angle
