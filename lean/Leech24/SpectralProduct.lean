import Leech24.PolarBasis

/-!
# The exact determinant factor in equation (24)
-/
namespace Leech24.Intermediate
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open Frame Extraction Coordinates

open Gaussian Representatives
open Real (pi sqrt)
variable {b b' : OrthonormalBasis Ax ℝ Space} {r z : Ax → ℝ} {a f τ : ℝ}


def fourth (a f x : ℝ) := sqrt (sqrt (F a f x))

theorem fourth_pos {x : ℝ} (hx : 0 < x) (a f : ℝ) :
    0 < fourth a f x := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (F_pos hx a f))

theorem fourth_four {x : ℝ} (hx : 0 < x) (a f : ℝ) :
    (fourth a f x)^4 = F a f x := by
  rw [fourth,show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (F_pos hx a f).le]

theorem spectrum_norm (ha : 0 < a) (f : ℝ) (hr : ∀ i, 0 < r i) (i : Ax) :
    ‖spectrum a f r i‖ = a * (fourth a f (r i))^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,spectrum_re,mul_pow a ((fourth a f (r i))^2),
    ← pow_mul,fourth_four (hr i) a f]
  have hi : (spectrum a f r i).im = -(f*r i-2*pi) := by simp [Gaussian.spectrum]
  rw [hi,F]; field_simp

theorem spectrum_det (ha : 0 < a) (f : ℝ) (hr : ∀ i, 0 < r i) :
    ‖rootDet (spectrum a f r)‖ = a^12 * ∏ i, fourth a f (r i) := by
  have hp := Finset.prod_pos (s := Finset.univ) fun i _ => fourth_pos (hr i) a f
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [rootDet_norm_sq,spectrum_norm ha f hr,Finset.prod_mul_distrib,
    Finset.prod_pow,Finset.prod_const,Finset.card_univ,show Fintype.card Ax = 24 by simp [Ax]]
  rw [mul_pow,← pow_mul]

end
end Leech24.Intermediate
