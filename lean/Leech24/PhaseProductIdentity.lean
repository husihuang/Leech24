import Leech24.PhaseScalar

/-!
# Product factorization of the three phase experiments
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

theorem phase_sum {Y : Type} [Fintype Y] (g : Y → ℝ) :
    phase (∑ i, g i) = ∏ i, phase (g i) := by
  simp only [phase,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

theorem split_product (t : Test) (x : X) (v : ZVec) (j : ℕ) :
    ∏ i, scalar t j (level i) (num x i) (v i) =
      testPrimal t (point x) (iv v) * phase ((j:ℝ)*tot v/2) := by
  simp_rw [scalar_formula]
  rw [testPrimal,wave,coord.q_eq,tot_eq,Int.cast_sum,gauss]
  simp only [dotProduct,Finset.mul_sum,Finset.sum_div,phase_sum,
    Finset.prod_mul_distrib,coord_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    iv_at,point_eval,diag_entry,mul_div_assoc]

theorem eq_zero_test (t : Test) (x : X) (v : ZVec) :
    ∏ i, scalar t 0 (level i) (num x i) (v i) = testPrimal t (point x) (iv v) := by
  simp [split_product]

theorem eq_one_test (t : Test) (x : X) (v : ZVec) :
    ∏ i, scalar t 1 (level i) (num x i) (v i) =
      phase ((tot v:ℝ)/2) * testPrimal t (point x) (iv v) := by
  simp [split_product,mul_comm]

end
end Leech24.PhaseTest
