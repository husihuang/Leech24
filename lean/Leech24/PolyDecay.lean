import Leech24.ScalarCorners
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Exponential decay for an arbitrary polynomial times a Gaussian
-/
namespace Leech24.Laguerre
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Intermediate Polynomial
open Real (pi exp)
variable {P H Q K : ℝ[X]} {s t a b x : ℝ}

theorem dominated (P : ℝ[X]) (ha : 0 < a) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, 0 ≤ x → |P.eval x| ≤ R * exp (a*x) := by
  induction P using Polynomial.induction_on generalizing a with
  | C z =>
    refine ⟨|z|,abs_nonneg _,fun x hx => ?_⟩
    rw [eval_C]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  | add P Q hp hq =>
    obtain ⟨r,hr,h₁⟩ := hp ha
    obtain ⟨s,hs,h₂⟩ := hq ha
    refine ⟨r+s,add_nonneg hr hs,fun x hx => ?_⟩
    rw [eval_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₁ x hx) (h₂ x hx))
  | monomial n z hp =>
    obtain ⟨r,hr,ht⟩ := hp (half_pos ha)
    refine ⟨r*(2/a),by positivity,fun x hx => ?_⟩
    have hv : x ≤ (2/a)*exp (a/2*x) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ha]
      linarith only [Real.add_one_le_exp (a/2*x)]
    rw [pow_succ,← mul_assoc,eval_mul,eval_X,abs_mul,abs_of_nonneg hx]
    apply (mul_le_mul (ht x hx) hv hx (by positivity)).trans
    rw [mul_mul_mul_comm,← Real.exp_add,show a/2*x + a/2*x = a*x by ring]

def value (P : ℝ[X]) (x : ℝ) := P.eval x * exp (-x)

theorem value_bound (P : ℝ[X]) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, 0 ≤ x → |value P x| ≤ R * exp (-(x/2)) := by
  obtain ⟨R,hR,h⟩ := dominated P (by norm_num : (0:ℝ) < 1/2)
  refine ⟨R,hR,fun x hx => ?_⟩
  rw [value,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_right (h x hx) (Real.exp_pos _).le)
  rw [mul_assoc,← Real.exp_add,show 1/2*x + -x = -(x/2) by ring]

end
end Leech24.Laguerre
