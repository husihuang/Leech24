import Leech24.PackedTaylor

/-!
# Uniform error in the quadratic expression at the rational approximation to pi
-/
namespace Leech24.QuadraticFit
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate
open Real (exp pi)
variable {x t : ℝ} {a f b c d τ : ℚ} {w : ℕ} {B : Band}

def ε : ℚ := 1/10^12

def central (a f : ℚ) (x : ℝ) :=
  (1+x)^2 + (((f:ℝ)*(1+x)-2*p₀)/(a:ℝ))^2

theorem uniform (ha : 1 < (a:ℝ)) (hf : 0 < (f:ℝ)) (hf' : (f:ℝ) ≤ 8)
    (hx : -51/100 ≤ x) (hx' : x ≤ 75/100) :
    |central a f x - F a f (1+x)| ≤ (ε:ℝ) := by
  have hy : 0 ≤ (f:ℝ)*(1+x) := mul_nonneg hf.le (by linarith)
  have hy' : (f:ℝ)*(1+x) ≤ 14 := by nlinarith only [hf,hf',hx']
  have hp : |pi-p₀| ≤ 1/10^15 := by
    rw [abs_of_nonneg (sub_nonneg.mpr lower_pi)]
    have := upper_pi
    unfold p₀ p₁ at *
    linarith
  have hv : |2*((f:ℝ)*(1+x))-2*(pi+p₀)| ≤ 32 := by
    have hl := lower_pi
    have hu := upper_pi
    unfold p₀ p₁ at *
    rw [abs_le]
    constructor <;> linarith
  rw [show central a f x - F a f (1+x) =
    2*(pi-p₀)*(2*((f:ℝ)*(1+x))-2*(pi+p₀))/(a:ℝ)^2 by unfold central F; ring]
  rw [abs_div,abs_of_nonneg (sq_nonneg (a:ℝ)),abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_self (by positivity) (one_le_pow₀ ha.le)).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) hv
      (abs_nonneg _) (by positivity)).trans (by norm_num [ε]))

theorem bracket (ha : 1 < (a:ℝ)) (hf : 0 < (f:ℝ)) (hf' : (f:ℝ) ≤ 8)
    (hx : -51/100 ≤ x) (hx' : x ≤ 75/100) :
    central a f x - (ε:ℝ) ≤ F a f (1+x) ∧
    F a f (1+x) ≤ central a f x + (ε:ℝ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (uniform ha hf hf' hx hx')
  constructor <;> linarith only [hl,hu]

end
end Leech24.QuadraticFit
