import Leech24.Equation25

/-!
# The contribution of a clipped direction
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}

def direction (a f τ x : ℝ) := max (fourth a f x)⁻¹ (fourth a f x * sqrt (2*a*τ) / pi)

theorem direction_pos {x : ℝ} (hx : 0 < x) (a f τ : ℝ) :
    0 < direction a f τ x := (inv_pos.mpr (fourth_pos hx a f)).trans_le (le_max_left _ _)

theorem divided_min {t u v : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (hv : 0 < v) :
    t / sqrt (min u v) = max (t / sqrt u) (t / sqrt v) := by
  rcases le_total u v with h|h
  · rw [min_eq_left h, max_eq_left (div_le_div_of_nonneg_left ht
      (Real.sqrt_pos.mpr hu) (Real.sqrt_le_sqrt h))]
  · rw [min_eq_right h, max_eq_right (div_le_div_of_nonneg_left ht
      (Real.sqrt_pos.mpr hv) (Real.sqrt_le_sqrt h))]

theorem direction_factor {x : ℝ} (hx : 0 < x) (ha : 0 < a) (f : ℝ) (ht : 0 < τ) :
    fourth a f x / sqrt (min (2*a*F a f x) (pi^2/τ)) =
    direction a f τ x / sqrt (2*a) := by
  have hp := Real.pi_pos
  have hd := fourth_pos hx a f
  have hv := F_pos hx a f
  rw [divided_min hd.le (by positivity) (by positivity),direction,
    ← max_div_div_right (Real.sqrt_nonneg (2*a))]
  congr 1
  · rw [Real.sqrt_mul (by positivity : 0 ≤ 2*a),
      show sqrt (F a f x) = fourth a f x ^ 2 from (Real.sq_sqrt (Real.sqrt_nonneg _)).symm]
    field_simp
  · rw [Real.sqrt_div (by positivity : 0 ≤ pi^2), Real.sqrt_sq hp.le,
      Real.sqrt_mul (by positivity : 0 ≤ 2*a)]
    field_simp

end
end Leech24.Intermediate
