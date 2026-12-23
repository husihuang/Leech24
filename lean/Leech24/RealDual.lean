import Leech24.Gaussian

/-!
# Real Gaussian left after taking absolute values in (21)

We use Bᵢ = |zᵢ|² / Re zᵢ. The two dual powers of π cancel
coordinate by coordinate. The determinant factors are verified by
squaring nonnegative real numbers.
-/
namespace Leech24.Gaussian
noncomputable section
open Real (pi)
open Complex (I)
variable {ι : Type} [Fintype ι]

def realCoeffs (b : ι → ℝ) (i : ι) := (b i : ℂ)
def width (z : ι → ℂ) (i : ι) : ℝ := ‖z i‖ ^ 2 / (z i).re
def positiveDual (z : ι → ℂ) := dual (realCoeffs (width z))
def realValue (b x : ι → ℝ) := Real.exp (-(∑ i, b i * x i ^ 2))

variable {z : ι → ℂ}

omit [Fintype ι] in
theorem good.width_pos (h : good z) (i : ι) : 0 < width z i :=
  div_pos (pow_pos (norm_pos_iff.mpr (h.ne i)) _) (h i)

omit [Fintype ι] in
theorem good.real_good (h : good z) : good (realCoeffs (width z)) :=
  h.width_pos

omit [Fintype ι] in
theorem good.positiveDual_good (h : good z) : good (positiveDual z) := h.real_good.dual_good

omit [Fintype ι] in
theorem dual_positiveDual (z : ι → ℂ) :
    dual (positiveDual z) = realCoeffs (width z) := by
  funext i
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact div_div_cancel₀ (pow_ne_zero 2 hp)

omit [Fintype ι] in
theorem good.real_part (h : good z) (i : ι) :
    (dual z i).re = pi ^ 2 / width z i := by
  rw [dual, ← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re,
    Complex.normSq_eq_norm_sq, width]
  have hr := h i
  have hn := norm_pos_iff.mpr (h.ne i)
  field_simp

theorem gauss_real (b x : ι → ℝ) :
    gauss (realCoeffs b) x = (realValue b x : ℂ) := by
  simp only [gauss, realCoeffs, realValue, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Finset.sum_neg_distrib,
    Complex.exp_sum, neg_mul]

theorem good.dual_norm (h : good z) (x : ι → ℝ) :
    (‖gauss (dual z) x‖ : ℂ) = gauss (positiveDual z) x := by
  have he : positiveDual z = realCoeffs (fun i => pi ^ 2 / width z i) := by
    funext i
    simp [positiveDual, dual, realCoeffs]
  rw [he, gauss_real, gauss_norm, realValue]
  simp only [h.real_part]

theorem rootDet_norm_sq (z : ι → ℂ) :
    ‖rootDet z‖ ^ 2 = ∏ i, ‖z i‖ := by
  rw [← norm_pow, rootDet_sq, norm_prod]

theorem good.root_pos (h : good z) : 0 < ‖rootDet z‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have ht : (∏ i, z i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h.ne i
  apply ht
  rw [← rootDet_sq, hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem width_det (z : ι → ℂ) :
    (∏ i, width z i) = (‖rootDet z‖ ^ 2) ^ 2 / ∏ i, (z i).re := by
  simp only [width, Finset.prod_div_distrib, Finset.prod_pow, rootDet_norm_sq]

theorem good.prefactor_norm (h : good z) (hc : Fintype.card ι = 24) :
    ‖prefactor (positiveDual z)‖ = Real.sqrt (∏ i, width z i) / pi ^ 12 := by
  have hh (i : ι) : ‖(pi : ℂ) / positiveDual z i‖ = width z i / pi := by
    have hp := Real.pi_pos
    have hb := h.width_pos i
    rw [positiveDual, dual, realCoeffs, norm_div, norm_div, norm_pow,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hp, abs_of_pos hb]
    field_simp
  have hp := Real.pi_pos
  have hn := Finset.prod_nonneg (s := Finset.univ) (fun i _ => (h.width_pos i).le)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← norm_pow, prefactor, ← Finset.prod_pow, div_pow, Real.sq_sqrt hn, ← pow_mul]
  simp only [root_square, norm_prod, hh]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hc]

def spectrum (a f : ℝ) (r : ι → ℝ) (i : ι) :=
  ((a * r i : ℝ) : ℂ) - Complex.I * ((f * r i - 2 * pi : ℝ) : ℂ)

omit [Fintype ι] in
theorem spectrum_re (a f : ℝ) (r : ι → ℝ) (i : ι) :
    (spectrum a f r i).re = a * r i := by simp [spectrum]

omit [Fintype ι] in
theorem good_spectrum {a : ℝ} (ha : 0 < a) (f : ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    good (spectrum a f r) := fun i => (spectrum_re _ _ _ _).symm ▸ mul_pos ha (hr i)

omit [Fintype ι] in
theorem width_formula {a : ℝ} (ha : 0 < a) (f : ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (i : ι) :
    width (spectrum a f r) i = a * r i + (f * r i - 2 * pi) ^ 2 / (a * r i) := by
  rw [width, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, spectrum_re]
  have hi : (spectrum a f r i).im = -(f * r i - 2 * pi) := by
    simp [spectrum]
  rw [hi]
  have hri := hr i
  field_simp

theorem det_formula (hc : Fintype.card ι = 24) {a : ℝ} (ha : 0 < a)
    (f : ℝ) {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    Real.sqrt (∏ i, width (spectrum a f r) i) =
      ‖rootDet (spectrum a f r)‖ ^ 2 / (a ^ 12 * Real.sqrt (∏ i, r i)) := by
  have hw := good_spectrum ha f hr
  have hn := Finset.prod_nonneg (s := Finset.univ) (fun i _ => (hw.width_pos i).le)
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hn, width_det, div_pow, mul_pow, ← pow_mul a 12 2,
    Real.sq_sqrt (Finset.prod_nonneg (fun i _ => (hr i).le))]
  simp only [spectrum_re, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hc]

end
end Leech24.Gaussian
