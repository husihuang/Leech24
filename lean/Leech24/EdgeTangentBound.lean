import Leech24.WeightedSum

/-!
# Logarithmic tangent inequalities on the full positive half-line
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical



open Cert Enclose Intermediate
variable {B : Band} {t x : ℝ}

open Real
open Frame Extraction Angle

variable {r z y a b : ℝ}

/-- Tangent to the logarithm followed by a completed square. -/
theorem tangent (hr : 0 < r) (hy : 0 < y)
    (hz : log (1.282678*r) ≤ z)
    (ha : a*r ≤ 2*(1-τ*z)+τ)
    (hb : 1-τ*z+τ ≤ b*r^2) (hn : 0 ≤ 1-τ*z+τ) :
    (a-b*y)*y ≤ 1-τ*log (1.282678*y) := by
  have ht : 0 < τ := by norm_num [τ]
  have hl := log_le_sub_one_of_pos (div_pos hy hr)
  have he : log (1.282678*y) = log (1.282678*r)+log (y/r) := by
    rw [log_mul (by norm_num) hy.ne',log_mul (by norm_num) hr.ne',log_div hy.ne' hr.ne']
    ring
  have hm : r*log (1.282678*y) ≤ r*z+y-r := by
    have hi := mul_le_mul_of_nonneg_left hl hr.le
    rw [mul_sub,mul_div_cancel₀ _ hr.ne',mul_one] at hi
    rw [he]
    linarith only [hi,mul_le_mul_of_nonneg_left hz hr.le]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  have hsq := mul_nonneg hn (sq_nonneg (y-r))
  linarith only [mul_le_mul_of_nonneg_left hm (mul_pos ht hr).le,
    mul_le_mul_of_nonneg_right ha (mul_pos hy hr).le,
    mul_le_mul_of_nonneg_right hb (sq_nonneg y),hsq]

structure Slope where
  atR : ℚ
  logTop : ℚ
  alpha : ℚ
  beta : ℚ

namespace Slope
variable {m : Slope}

def weight (m : Slope) := 1-48561/10000*m.logTop
def test (m : Slope) := decide (0 < m.atR) &&
  (Input.real m.logTop).small 512 &&
  decide (1282678/1000000*m.atR ≤ (Input.real m.logTop).lower) &&
  decide (m.alpha*m.atR ≤ 2*m.weight + 48561/10000) &&
  decide (m.weight + 48561/10000 ≤ m.beta*m.atR^2) &&
  decide (0 ≤ m.weight + 48561/10000)

theorem cast_weight (m : Slope) : (m.weight:ℝ) = 1 - τ*m.logTop := by
  norm_num [weight,τ]

theorem from_test (hc : m.test = true) (hy : 0 < y) :
    ((m.alpha:ℝ) - m.beta*y)*y ≤ 1-τ*log (1.282678*y) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hr,he⟩,hl⟩,ha⟩,hb⟩,hn⟩
  have hp : 0 < (m.atR:ℝ) := by exact_mod_cast hr
  have hu : 1.282678* (m.atR:ℝ) ≤ exp m.logTop := by
    apply le_trans _ (Input.real_bounds he).1
    have hh := (Rat.cast_le (K := ℝ)).mpr hl
    norm_num at hh ⊢
    exact hh
  have h₁ := (Rat.cast_le (K := ℝ)).mpr ha
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hb
  have h₃ := (Rat.cast_le (K := ℝ)).mpr hn
  apply tangent hp hy ((log_le_iff_le_exp (by positivity)).mpr hu)
  all_goals norm_num [cast_weight,τ] at h₁ h₂ h₃ ⊢
  all_goals assumption

end Slope

end
end Leech24.Radial
