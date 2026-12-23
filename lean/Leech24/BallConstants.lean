import Leech24.ReferenceBounds
import Leech24.ScalarCorners
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Euclidean volumes and normalized constants in the angular estimate
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Real MeasureTheory Set
variable {x y : ℝ} {p b : ℚ} {n : ℕ}

def kappa (n : ℕ) : ℝ := (√π)^n / Gamma (n/2+1)

theorem kappa_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    volume.real (Metric.ball (0:E) 1) = kappa (finrank ℝ E) := by
  rw [measureReal_def,InnerProductSpace.volume_ball,ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.toReal_ofReal]
  · rfl
  positivity

theorem kappa_pos (n : ℕ) : 0 < kappa n := by unfold kappa; positivity

theorem gamma_twelve : Gamma 13 = 479001600 := by
  rw [show (13:ℝ) = ((12:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

theorem gamma_twentyfour : Gamma 25 = 620448401733239439360000 := by
  rw [show (25:ℝ) = ((24:ℕ):ℝ)+1 by norm_num,Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

theorem gamma_half : Gamma (25/2) =
    620448401733239439360000 * √π / (2^24*479001600) := by
  have h := Gamma_mul_Gamma_add_half (25/2)
  rw [show (25:ℝ)/2+1/2 = 13 by norm_num,show 2*((25:ℝ)/2) = 25 by norm_num,
    gamma_twelve,gamma_twentyfour,show (1:ℝ)-25 = -((24:ℕ):ℝ) by norm_num,
    rpow_neg (by norm_num),rpow_natCast] at h
  linarith only [h]

theorem k24 : kappa 24 = π^12 / 479001600 := by
  rw [kappa,show ((24:ℕ):ℝ)/2+1 = 13 by norm_num,gamma_twelve,
    show 24 = 2*12 by decide,pow_mul,sq_sqrt pi_pos.le]

theorem k23 : kappa 23 = 2^24*479001600 * π^11 / 620448401733239439360000 := by
  rw [kappa,show ((23:ℕ):ℝ)/2+1 = 25/2 by norm_num,gamma_half,
    show 23 = 2*11+1 by decide,pow_succ,pow_mul,sq_sqrt pi_pos.le]
  have hp := sqrt_pos.mpr pi_pos
  field_simp

open Intermediate
theorem v_limit : 4096*(kappa 24 / regularV) ≤ 25*1.282678 := by
  rw [← mul_div_assoc,div_le_iff₀ (lt_trans (by norm_num) regularV_low)]
  have hh := pow_le_pow_left₀ pi_pos.le upper_pi 12
  rw [k24]
  unfold p₁ at hh
  linarith only [hh,regularV_low]

theorem e_limit : 4096*(kappa 23 / (24*regularE)) ≤ 0.650353/321.1342 := by
  have he : 0 < regularE := lt_trans (by norm_num) regularE_low
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ pi_pos.le upper_pi 11
  rw [k23]
  unfold p₁ at hh
  linarith only [hh,regularE_low]

end
end Leech24.Dirichlet
