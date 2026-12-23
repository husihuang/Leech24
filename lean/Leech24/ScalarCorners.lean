import Leech24.IsotropicProduct
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The four endpoints in the isotropic bound
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}

theorem lower_pi : p₀ ≤ pi := by unfold p₀; linarith only [Real.pi_gt_d20]
theorem upper_pi : pi ≤ p₁ := by unfold p₁; linarith only [Real.pi_lt_d20]

theorem quadratic_ends {g : ℝ → ℝ} {l h x A B : ℝ} (hx : l ≤ x) (hx' : x ≤ h)
    (ha : 0 ≤ A)
    (he : (h-x)*g l + (x-l)*g h = (h-l)*(g x + A*(x-l)*(h-x)))
    (hl : g l ≤ B) (hh : g h ≤ B) : g x ≤ B := by
  rcases hx.eq_or_lt with hi|hi
  · rwa [← hi]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (hi.trans_le hx'))
  have ht := mul_nonneg (sub_nonneg.mpr (hx.trans hx'))
    (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hx)) (sub_nonneg.mpr hx'))
  linarith only [he,ht,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hx)]

def corner (a f p t : ℝ) :=
  (1+t/24)^2 + ((f*(1+t/24)-2*p)/a)^2 + (1+f^2/a^2)*(546/1000)/24

theorem mean_ends {t R : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 735/1000)
    (hc : ∀ p ∈ ({p₀,p₁} : Finset ℝ), ∀ y ∈ ({0,735/1000} : Finset ℝ), corner a f p y ≤ R) :
    meanCap a f t ≤ R := by
  have hp (p) (h : p ∈ ({p₀,p₁} : Finset ℝ)) : corner a f p t ≤ R := by
    apply quadratic_ends (g := corner a f p) ht ht'
      (by positivity : 0 ≤ (1+f^2/a^2)/24^2) _ (hc p h _ (by simp)) (hc p h _ (by simp))
    unfold corner; ring
  apply quadratic_ends (g := fun p => corner a f p t) lower_pi upper_pi
    (by positivity : 0 ≤ 4/a^2) _ (hp p₀ (by simp)) (hp p₁ (by simp))
  unfold corner; ring

end
end Leech24.Intermediate
