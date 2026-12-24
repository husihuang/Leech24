import Leech24.PhaseWindow
import Leech24.PhaseIntervals
import Leech24.PhaseChecks00
import Leech24.PhaseChecks01
import Leech24.PhaseChecks10
import Leech24.PhaseChecks11
import Leech24.PhaseChecks20
import Leech24.PhaseChecks21

/-!
# Detecting all three sign errors before taking norms
-/
namespace Leech24.PhaseTest
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Frame Gaussian
open Real (pi)
open Complex (I)
open Finset

theorem tests (t : Test) : TableOK t := by
  intro j hj
  have he : j = 0 ∨ j = 1 := by omega
  fin_cases t <;> rcases he with rfl|rfl
  · exact checked00
  · exact checked01
  · exact checked10
  · exact checked11
  · exact checked20
  exact checked21

theorem separates :
    ((-9:ℝ) < (2*Θ).re ∧ (2*Θ).re < -8) ∧
    ((-2:ℝ) < (2*total 1).re ∧ (2*total 1).re < -1) ∧
    (3 < (2*total 2).re ∧ (2*total 2).re < 4) := by
  have h := window (tests 0) bound0
  rw [normal_total] at h
  exact ⟨by simpa using h,by simpa using window (tests 1) bound1,by simpa using window (tests 2) bound2⟩

theorem theta_nonzero : Θ ≠ 0 := by
  intro h
  have hh := separates.1.2
  rw [h,mul_zero,Complex.zero_re] at hh
  norm_num at hh

theorem wrong_constant : ¬ HasSum (dualSeries 1) (2*w*Θ) := by
  intro h
  have hh : total 1 = Θ := by
    rw [(sum_identity 1).unique (h.mul_left coef),← mul_assoc,natural_scale,one_mul]
  have hu := separates.2.1.1
  rw [hh] at hu
  linarith only [separates.1.2,hu]

theorem wrong_shift : ¬ HasSum (dualSeries 2) (2*w*Θ) := by
  intro h
  have hh : total 2 = Θ := by
    rw [(sum_identity 2).unique (h.mul_left coef),← mul_assoc,natural_scale,one_mul]
  have hu := separates.2.2.1
  rw [hh] at hu
  linarith only [separates.1.2,hu]

theorem wrong_root : ¬ HasSum (dualSeries 0)
    (2*((∏ i, Z i)^(1/2:ℂ) / (pi:ℂ)^12)*Θ) := by
  intro h
  have hp : (pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [wrong_branch.2.1,exact_factor,neg_div,mul_div_cancel_left₀ _ (pow_ne_zero _ hp),
    mul_neg,neg_mul] at h
  have hh := congrArg (fun z => coef*z) (test_normal.unique h)
  change coef*(2*w*Θ) = coef*(-(2*w*Θ)) at hh
  rw [mul_neg,← mul_assoc,natural_scale,one_mul] at hh
  exact theta_nonzero (CharZero.eq_neg_self_iff.mp hh)

theorem phase_diagnostic :
    HasSum (dualSeries 0) (2*w*Θ) ∧
    ¬ HasSum (dualSeries 1) (2*w*Θ) ∧
    ¬ HasSum (dualSeries 2) (2*w*Θ) ∧
    ¬ HasSum (dualSeries 0) (2*((∏ i, Z i)^(1/2:ℂ) / (pi:ℂ)^12)*Θ) :=
  ⟨test_normal,wrong_constant,wrong_shift,wrong_root⟩

end
end Leech24.PhaseTest
