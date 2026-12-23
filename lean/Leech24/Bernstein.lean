import Leech24.EdgeData

/-!
# Clearing the positive denominators in (H3)

The second argument L of polyV will be either zero or (x−1/12)².
The equality is proved before specializing to either interval.
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Bernstein

def B7 (t b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ) :=
  b₀*(1-t)^7 + 7*b₁*t*(1-t)^6 + 21*b₂*t^2*(1-t)^5 + 35*b₃*t^3*(1-t)^4 +
  35*b₄*t^4*(1-t)^3 + 21*b₅*t^5*(1-t)^2 + 7*b₆*t^6*(1-t) + b₇*t^7

theorem B7_pos {t b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (h₀ : 0 < b₀) (h₁ : 0 < b₁) (h₂ : 0 < b₂)
    (h₃ : 0 < b₃) (h₄ : 0 < b₄) (h₅ : 0 < b₅) (h₆ : 0 < b₆) (h₇ : 0 < b₇) :
    0 < B7 t b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ := by
  unfold B7
  rcases hu.eq_or_lt with rfl | h
  · simpa using h₇
  · have hpos := sub_pos.mpr h
    positivity

def den (x : ℝ) := 1+0.56*x
def scale (x : ℝ) := 96*lam*edgeW x*(den x)^2

theorem den_pos {x : ℝ} (hx : 0 ≤ x) : 0 < den x := by unfold den; positivity

theorem scale_pos {x : ℝ} (hx : 0 ≤ x) : 0 < scale x :=
  mul_pos (mul_pos (mul_pos (by norm_num) lam_pos) (edgeW_pos x)) (pow_pos (den_pos hx) _)

def polyV (x L : ℝ) :=
  (scale x * (1+p*m+(p+1)*b*shift x-p*a*0.9787*(shift x)^2
    -2*ζ*(23*m-a*shift x)*L + 4*ζ*edgeU x*(shift x)^2/23)
    -(96*lam*edgeW x)*den x*τ*9.9*(shift x)^2
    +(-τ*θ*9.9*(shift x)^2+den x*ζ*a*(2*L+8*(shift x)^2/23))^2)/(p+1)

theorem den_E {x : ℝ} (hx : 0 ≤ x) : den x * edgeE x = 9.9*(shift x)^2 :=
  mul_div_cancel₀ _ (den_pos hx).ne'

theorem scale_cost {x : ℝ} (hx : 0 ≤ x) : scale x * sqCost x =
    (-τ*θ*9.9*(shift x)^2+den x*ζ*a*(2*edgeL x+8*(shift x)^2/23))^2 := by
  have he : scale x * sqCost x = (den x * edgeJ x)^2 := by
    have hl := lam_pos
    have hw := edgeW_pos x
    rw [scale,sqCost]
    field_simp
  rw [he,edgeJ,mul_add,← mul_assoc, mul_comm (den x) (-τ*θ),mul_assoc _ (den x),den_E hx]
  ring

theorem scale_V {x : ℝ} (hx : 0 ≤ x) : scale x * edgeV x = polyV x (edgeL x) := by
  rw [polyV,← scale_cost hx,edgeV,edgeG]
  have he : scale x * edgeE x = (96*lam*edgeW x)*den x*9.9*(shift x)^2 := by
    rw [scale, sq, ← mul_assoc, mul_assoc _ (den x) (edgeE x),den_E hx]
    ring
  rw [← mul_div_assoc]
  congr 1
  linear_combination -τ * he

end Bernstein

end
end Leech24.Angle
