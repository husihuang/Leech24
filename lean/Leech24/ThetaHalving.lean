import Leech24.DensitySign

/-!
# The factor for halving the positive Gaussian parameter
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Frame Extraction Intermediate Laguerre
open Real (pi exp)
variable {L : Submodule ℤ Space} [DiscreteTopology L] [IsZLattice ℝ L]
variable {s : ℝ}

theorem real_poisson (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]
    (hs : 0 < s) :
    thetaReal L s = rho L * (pi/s)^12 * thetaReal (recip L) (pi^2/s) := by
  simpa only [weighted_one] using paired_one.transform L hs

theorem theta_half (L : Submodule ℤ Space) [DiscreteTopology L] [IsZLattice ℝ L]
    (hs : 0 < s) : thetaReal L (s/2) ≤ 4096 * thetaReal L s := by
  have hπ := Real.pi_pos
  have hρ := rho_pos L
  rw [real_poisson L (half_pos hs),real_poisson L hs,
    show pi/(s/2) = 2*(pi/s) by ring,mul_pow]
  have he : thetaReal (recip L) (pi^2/(s/2)) ≤ thetaReal (recip L) (pi^2/s) := by
    apply Summable.tsum_le_tsum _ (exp_sum (recip L) (by positivity : 0 < pi^2/(s/2)))
      (exp_sum (recip L) (by positivity : 0 < pi^2/s))
    intro v
    rw [Real.exp_le_exp]
    have ht : pi^2/s ≤ pi^2/(s/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right (neg_le_neg ht) (q_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  exact le_of_eq (by ring)

theorem exp_small (x : ℝ) (hx : 13 ≤ x) : exp (-x) ≤ 1/8192 := by
  have h : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have he : 8192 ≤ exp x := by
    calc
      (8192:ℝ) = 2^13 := by norm_num
      _ ≤ exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) h 13
      _ = exp ((13:ℕ)*1) := (Real.exp_nat_mul _ _).symm
      _ ≤ exp x := Real.exp_le_exp.mpr (by norm_num; exact hx)
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) he

end
end Leech24.Radial
