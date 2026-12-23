import Leech24.FourierProjection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An elementary contraction on the inversion of a vertical segment
-/
namespace Leech24.HarmonicTheta
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Gaussian Coordinates Cover
open Real (pi)
open Complex (I)

variable {L : Submodule ℤ Space} {w : ℂ} {d : Ax → ℝ}
  {B : OrthonormalBasis Ax ℝ Space} {t : ℝ} {x : Space}

theorem exp_small : Real.exp (-pi) ≤ 1/20 := by
  have h₁ : 20 < Real.exp 3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    have hh := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (show (3:ℕ) ≠ 0 by decide)
    exact lt_trans (by norm_num) hh
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h₁.trans (Real.exp_lt_exp.mpr Real.pi_gt_three)).le

theorem ratio_le (hw : 1 ≤ w.re) : ‖ratio w‖ ≤ 1/20 := by
  rw [ratio_norm]
  exact le_trans (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) exp_small

theorem seven_scale {y : ℝ} (hy : 1 ≤ y) : y^7 ≤ 4/3 * Real.exp (6*(y-1)) := by
  have hh : y ≤ (7/6:ℝ) * Real.exp (6/7*y - 1) := by
    linarith [Real.add_one_le_exp (6/7*y-1)]
  have ht : (7/6:ℝ)^7 ≤ 4/3 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    _ ≤ ((7/6:ℝ) * Real.exp (6/7*y - 1))^7 := pow_le_pow_left₀ (by linarith) hh _
    _ ≤ (4/3 * Real.exp 1) * Real.exp (7*(6/7*y-1)) := by
      rw [mul_pow,← Real.exp_nat_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring

theorem ratio_scaled (hw : 1 ≤ w.re) : w.re^7 * ‖ratio w‖ ≤ 1/15 := by
  apply (mul_le_mul_of_nonneg_right (seven_scale hw) (norm_nonneg _)).trans
  rw [ratio_norm,mul_assoc,← Real.exp_add]
  have he : 6*(w.re-1) + -(2*pi)*(w.re-1/2) ≤ -pi := by nlinarith [Real.pi_gt_three]
  have hh := (Real.exp_le_exp.mpr he).trans exp_small
  linarith

theorem line_inv (ht : t ∈ Set.Icc (-1/2:ℝ) (1/2)) :
    1 ≤ (line t)⁻¹.re ∧ ‖((line t)^14)⁻¹‖ = 128 * (line t)⁻¹.re^7 := by
  have hn : 0 < Complex.normSq (line t) :=
    Complex.normSq_pos.mpr (nz (by rw [line_re]; norm_num))
  have hl : Complex.normSq (line t) ≤ 1/2 := by
    rw [Complex.normSq_apply,line_re]
    have hi : (line t).im = -t := by simp [line]
    rw [hi]
    nlinarith [ht.1,ht.2]
  rw [Complex.inv_re,line_re,norm_inv,norm_pow]
  constructor
  · exact (le_div_iff₀ hn).mpr (by linarith)
  rw [Complex.normSq_eq_norm_sq,div_pow,← pow_mul]
  ring

end
end Leech24.HarmonicTheta
