import Leech24.EdgeData
import Leech24.LogQuadrature

/-!
# The vertex quartic in Appendix A.2.3

Both exact endpoint polynomials are expanded after subtracting the
same positive cubic. The interpolation step covers the full closed
interval for the moment.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Vertex

def C : ℝ := 24/25
def K : ℝ := 17/20
def Λ : ℝ := 20/17
def β (x : ℝ) := C * shift x
def z (x : ℝ) := K * β x
def Y (x : ℝ) := z x / (1+z x)
def ξ (μ : ℝ) := (1-2*μ)/23
def c₁ (μ : ℝ) := 1-μ-K+ξ μ
def c₂ (μ : ℝ) := μ*(Λ-1)-ξ μ*(Λ-1/25)
def Φ (μ x : ℝ) := z x - Real.log (1+z x) + c₁ μ * β x * Y x + c₂ μ * Y x^2

def Good (μ : ℝ) := 0.07216096 ≤ μ ∧ μ ≤ 0.07216097

def factor (z : ℝ) := (1+z)^2*(1+z/3)*(1+7*z/9)

def polyCore (μ z : ℝ) :=
  K^2/8*((1+7*z/9)+3*(1+z/3))*(1+z)^2 +
  c₁ μ*K*(1+z)*(1+z/3)*(1+7*z/9) +
  c₂ μ*K^2*(1+z/3)*(1+7*z/9)

def polynomial (μ x : ℝ) :=
  24*C^2*(1+0.56*x)*polyCore μ (z x) - 9.9*factor (z x)

def minor (u : ℝ) := 0.008-0.031*u+0.21*u^3

variable {x μ : ℝ}

theorem minor_pos {u : ℝ} (hu : 0 ≤ u) : 0 < minor u := by
  unfold minor
  rcases le_total u (1/4) with h | h
  · linarith [pow_nonneg hu 3]
  · have h₁ : 0.031 ≤ 0.21 * (u^2+u/4+1/16) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)]

theorem polynomial_lo (hx : 0 ≤ x) : 0 < polynomial 0.07216096 x := by
  let u := C*x
  have hu : 0 ≤ u := mul_nonneg (by norm_num [C]) hx
  have he : polynomial 0.07216096 x =
      minor u + (56512698274373/1220703125000000000:ℝ)
        + (2869588059174761/7019042968750000000:ℝ)*u^1
        + (32270424930863243/1684570312500000000:ℝ)*u^2
        + (118874977540483/33691406250000000:ℝ)*u^3
        + (28733472468841/215625000000000:ℝ)*u^4 := by
    simp only [polynomial, factor, polyCore, minor, u, c₁, c₂, ξ, Λ, z, β, K, C, shift]
    ring
  rw [he]
  have hm := minor_pos hu
  positivity

theorem polynomial_hi (hx : 0 ≤ x) : 0 < polynomial 0.07216097 x := by
  let u := C*x
  have hu : 0 ≤ u := mul_nonneg (by norm_num [C]) hx
  have he : polynomial 0.07216097 x =
      minor u + (56332444868261/1220703125000000000:ℝ)
        + (716702269921563/1754760742187500000:ℝ)*u^1
        + (21513200091707359/1123046875000000000:ℝ)*u^2
        + (79246762372479/22460937500000000:ℝ)*u^3
        + (1197227849013/8984375000000:ℝ)*u^4 := by
    simp only [polynomial, factor, polyCore, minor, u, c₁, c₂, ξ, Λ, z, β, K, C, shift]
    ring
  rw [he]
  have hm := minor_pos hu
  positivity

theorem polynomial_pos (h : Good μ) (hx : 0 ≤ x) : 0 < polynomial μ x := by
  have he : 0.00000001 * polynomial μ x =
      (0.07216097 - μ)*polynomial 0.07216096 x +
      (μ - 0.07216096)*polynomial 0.07216097 x := by
    unfold polynomial polyCore c₁ c₂ ξ
    ring
  apply pos_of_mul_pos_right _ (by norm_num : (0:ℝ) ≤ 0.00000001)
  rw [he]
  rcases h.1.eq_or_lt with rfl | hl
  · linarith only [polynomial_lo hx]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) (polynomial_lo hx).le)
      (mul_pos (sub_pos.mpr hl) (polynomial_hi hx))

theorem z_pos (hx : 0 ≤ x) : -1 < z x := by unfold z β C K shift; linarith

theorem factor_pos (hx : 0 ≤ x) : 0 < factor (z x) := by
  have h := z_pos hx
  exact mul_pos (mul_pos (pow_pos (by linarith) _) (by linarith)) (by linarith)

end Vertex

end
end Leech24.Angle
