import Leech24.ThetaExtremes

/-!
# One-sided values at the thresholds and the weight at equality
-/
namespace Leech24.Auxiliary
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Cert Enclose Radial Intermediate Frame Extraction Laguerre
open Real (exp pi)
variable {x t : ℝ} {a b c u : ℚ} {l : List (ℚ × ℚ)} {A : PairData}
  {w : ℕ} {B : Band}

namespace Recipe
variable {R : Recipe}

theorem Verified.near_bound (h : R.Verified A) (hl : 4 ≤ x) (hu : x ≤ 16/3) :
    phi A.primal (x/R.b) + (R.z:ℝ) + R.v + psi x R.l ≤ 0 := by
  have hh := h.segment h.s₁ (x := x)
    (by simpa [near] using div_le_div_of_nonneg_right hl h.pos.le)
    (by simpa [mid] using div_le_div_of_nonneg_right hu h.pos.le)
  rwa [Rat.cast_add,← add_assoc] at hh

theorem Verified.mid_bound (h : R.Verified A) (hl : 16/3 ≤ x) (hu : x ≤ 8) :
    phi A.primal (x/R.b) + (R.z:ℝ) + psi x R.l ≤ 0 :=
  h.segment h.s₂ (by simpa [mid] using div_le_div_of_nonneg_right hl h.pos.le)
    (by simpa [high] using div_le_div_of_nonneg_right hu h.pos.le)

theorem Verified.high_bound (h : R.Verified A) (hl : 8 ≤ x) :
    phi A.primal (x/R.b) + psi x R.l ≤ 0 := by
  rcases le_total 38 (x/R.b) with hr|hr
  · exact h.far hr
  have hh := h.segment h.s₃ (x := x)
    (by simpa [high] using div_le_div_of_nonneg_right hl h.pos.le) (by simpa using hr)
  simpa using hh

theorem Verified.point (h : R.Verified A) (hl : 4 ≤ x) :
    phi A.primal (x/R.b) + (R.z:ℝ)*weight x + (R.v:ℝ)*shortWeight x + psi x R.l ≤ 0 := by
  have hp : 0 < x := by linarith
  rw [weight,if_neg hp.ne',shortWeight,if_congr (and_iff_right hp) rfl rfl]
  rcases lt_trichotomy x 8 with h₁|h₁|h₁
  · rw [if_pos h₁,mul_one]
    split
    next h₂ => simpa only [mul_one] using h.near_bound hl h₂.le
    next h₂ => simpa only [mul_zero,add_zero] using h.mid_bound (not_lt.mp h₂) h₁.le
  · subst x
    norm_num
    linarith only [h.mid_bound (by norm_num : (16:ℝ)/3 ≤ 8) le_rfl,
      h.high_bound (le_rfl : (8:ℝ) ≤ 8)]
  rw [if_neg (not_lt.mpr h₁.le),if_neg h₁.ne',if_neg (show ¬ x < 16/3 by linarith)]
  simpa using h.high_bound h₁.le

end Recipe
end
end Leech24.Auxiliary
