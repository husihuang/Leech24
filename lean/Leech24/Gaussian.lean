import Leech24.Poisson
import Leech24.Decay
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The complex Gaussian in orthogonal coordinates, equation (21)

The determinant factor is a product of the individual square roots.
The hypotheses are merely positivity of the real parts. They are used
both for convergence and to fix the logarithm in the division identity.
-/
namespace Leech24.Gaussian
noncomputable section
open MeasureTheory Torus
open Real (pi)
open Complex (I)

variable {ι : Type} [Fintype ι]

def good (z : ι → ℂ) := ∀ i, 0 < (z i).re

def gauss (z : ι → ℂ) (x : ι → ℝ) :=
  ∏ i, Complex.exp (-z i * (x i : ℂ) ^ 2)

def dual (z : ι → ℂ) (i : ι) := (pi : ℂ) ^ 2 / z i

def prefactor (z : ι → ℂ) :=
  ∏ i, ((pi : ℂ) / z i) ^ (1 / 2 : ℂ)

def rootDet (z : ι → ℂ) := ∏ i, z i ^ (1 / 2 : ℂ)

def wave (z : ι → ℂ) (t x : ι → ℝ) := phase (t ⬝ᵥ x) * gauss z x

variable {z : ι → ℂ}

omit [Fintype ι] in
theorem good.ne (h : good z) (i : ι) : z i ≠ 0 := by
  intro hi
  simpa [hi] using h i

omit [Fintype ι] in
theorem good.dual_good (h : good z) : good (dual z) := by
  intro i
  rw [dual, ← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_pos (pow_pos Real.pi_pos _) (div_pos (h i) (Complex.normSq_pos.mpr (h.ne i)))

/-- Principal square root of a scalar quotient, before taking products. -/
theorem root_div {w : ℂ} (hw : 0 < w.re) :
    ((pi : ℂ) / w) ^ (1 / 2 : ℂ) =
      (pi : ℂ) ^ (1 / 2 : ℂ) / w ^ (1 / 2 : ℂ) := by
  have hw' : w ≠ 0 := by intro h; simp [h] at hw
  have hp : (pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh : w.arg ≠ pi := (Complex.arg_lt_pi_iff.mpr (Or.inl hw.le)).ne
  rw [div_eq_mul_inv (pi : ℂ) w, div_eq_mul_inv _ (w ^ (1 / 2 : ℂ)), ← Complex.inv_cpow _ _ hh,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hp (inv_ne_zero hw')),
    Complex.log_ofReal_mul Real.pi_pos (inv_ne_zero hw'),
    Complex.ofReal_log Real.pi_pos.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero hp, ← Complex.cpow_def_of_ne_zero (inv_ne_zero hw')]

theorem root_square (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_mul_nat]
  norm_num

theorem rootDet_sq (z : ι → ℂ) : rootDet z ^ 2 = ∏ i, z i := by
  simp only [rootDet, ← Finset.prod_pow, root_square]

theorem prefactor_even (h : good z) {n : ℕ} (hc : Fintype.card ι = 2 * n) :
    prefactor z = (pi : ℂ) ^ n / rootDet z := by
  unfold prefactor rootDet
  simp_rw [fun i => root_div (h i)]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hc, pow_mul, root_square]

theorem gauss_continuous (z : ι → ℂ) : Continuous (gauss z) := by
  apply continuous_finset_prod
  intro i _
  exact Complex.continuous_exp.comp
    (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_apply i)).pow 2))

theorem wave_continuous (z : ι → ℂ) (t : ι → ℝ) : Continuous (wave z t) := by
  have hd : Continuous (fun x : ι → ℝ => t ⬝ᵥ x) :=
    continuous_finset_sum _ fun _ _ => continuous_const.mul (continuous_apply _)
  exact (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp hd).mul continuous_const)).mul (gauss_continuous z)

theorem gauss_integrable (h : good z) : Integrable (gauss z) := by
  apply Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun i (x : ℝ) => Complex.exp (-z i * (x : ℂ) ^ 2))
  intro i
  simpa using integrable_cexp_quadratic (h i) 0 0

theorem wave_integrable (h : good z) (t : ι → ℝ) : Integrable (wave z t) := by
  refine (gauss_integrable h).norm.mono'
    (wave_continuous z t).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  simp [wave]

theorem kernel_factor (t w x : ι → ℝ) :
    phase (-(w ⬝ᵥ x)) * wave z t x =
      ∏ i, (Complex.exp (I * ((-2 : ℂ) * pi * ((w i - t i : ℝ) : ℂ)) * (x i : ℂ)) *
        Complex.exp (-z i * (x i : ℂ) ^ 2)) := by
  unfold wave gauss
  rw [← mul_assoc, ← phase_add, Finset.prod_mul_distrib]
  congr 1
  simp only [phase, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  push_cast
  ring

/-- The full anisotropic transform in the eigenbasis. -/
theorem transform_wave (h : good z) (t w : ι → ℝ) :
    transform (wave z t) w = prefactor z * gauss (dual z) (w - t) := by
  unfold transform
  simp_rw [kernel_factor]
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
    (fun i x => Complex.exp (I * ((-2 : ℂ) * pi * ((w i - t i : ℝ) : ℂ)) * x) *
      Complex.exp (-z i * x ^ 2))]
  unfold prefactor gauss
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourierIntegral_gaussian (h i)]
  unfold dual
  rw [Pi.sub_apply]
  congr 2
  have hn := h.ne i
  field_simp
  ring

theorem gauss_norm (z : ι → ℂ) (x : ι → ℝ) :
    ‖gauss z x‖ = Real.exp (-(∑ i, (z i).re * x i ^ 2)) := by
  simp only [gauss, norm_prod, Complex.norm_exp, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    neg_mul, ← Real.exp_sum, Finset.sum_neg_distrib]

/-- A uniform lower bound on the real parts controls the sup norm. -/
theorem gauss_bound {δ : ℝ} (hd : 0 < δ) (hδ : ∀ i, δ ≤ (z i).re) (x : ι → ℝ) :
    ‖gauss z x‖ ≤ Real.exp (-δ * ‖x‖ ^ 2) := by
  rw [gauss_norm, Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  have h0 (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ (z i).re * x i ^ 2 :=
    mul_nonneg (hd.le.trans (hδ i)) (sq_nonneg _)
  rcases isEmpty_or_nonempty ι with he | hn
  · have hx : x = 0 := Subsingleton.elim _ _
    rw [hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    simp
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖x j‖) Finset.univ_nonempty
  have he : ‖x‖ ≤ ‖x i‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hm j (Finset.mem_univ _)
  apply le_trans _ (Finset.single_le_sum h0 hi)
  rw [Real.norm_eq_abs] at he
  apply le_trans _ (mul_le_mul_of_nonneg_right (hδ i) (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [← sq_abs (x i)]
  exact pow_le_pow_left₀ (norm_nonneg _) he _

theorem good.exists_bound (h : good z) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ (z i).re := by
  rcases isEmpty_or_nonempty ι with he | hn
  · exact ⟨1, zero_lt_one, isEmptyElim⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j => (z j).re) Finset.univ_nonempty
  exact ⟨_, h i, fun j => hi j (Finset.mem_univ _)⟩

end
end Leech24.Gaussian
