import Leech24.Torus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multidimensional Poisson summation

The grid has covolume one. This version works at every real translate
and does not require the function to be real or even. We use Mathlib's
Fourier series theorem on a product of circles. Absolute convergence
of the sum of Fourier coefficients is explicit.
-/

namespace Leech24.Torus
noncomputable section
open MeasureTheory UnitAddTorus

variable {ι : Type} [Fintype ι]

def transform (f : (ι → ℝ) → ℂ) (w : ι → ℝ) : ℂ :=
  ∫ x : ι → ℝ, phase (-(w ⬝ᵥ x)) * f x

theorem monomial (k : ι → ℤ) (x : ι → ℝ) :
    mFourier k (pr x) = phase (castVec k ⬝ᵥ x) := by
  simp only [mFourier, ContinuousMap.coe_mk, pr, fourier_coe_apply, phase, dotProduct,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold castVec
  push_cast
  rw [div_one]
  congr 1
  ring

theorem minus_monomial (k : ι → ℤ) (x : ι → ℝ) :
    mFourier (-k) (pr x) = phase (-(castVec k ⬝ᵥ x)) := by
  rw [monomial, show castVec (-k) = -castVec k by ext; simp [castVec], neg_dotProduct]

/-- Absolute integrability on the whole space justifies the exchange
on the half-open box, with no boundary correction. -/
theorem unfold_box (g : (ι → ℝ) → ℂ) (hc : Continuous g) (hi : Integrable g) :
    (∫ x in box ι, ∑' z : Grid ι, g (z.val + x)) = ∫ x, g x := by
  letI : MeasurableVAdd (Grid ι) (ι → ℝ) :=
    ⟨fun _ => measurable_subtype_coe.add measurable_const⟩
  letI : VAddInvariantMeasure (Grid ι) (ι → ℝ) volume :=
    inferInstanceAs (VAddInvariantMeasure (grid ι).toAddSubgroup (ι → ℝ) volume)
  have hdom := ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) volume
  rw [hdom.integral_eq_tsum'' g hi]
  refine integral_tsum (f := fun z : Grid ι => fun x => g (z.val + x))
    (fun _ => (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable) ?_
  have hn : (∫⁻ x, ‖g x‖ₑ) ≠ ⊤ := hi.hasFiniteIntegral.ne
  rw [hdom.lintegral_eq_tsum'' (fun x => ‖g x‖ₑ)] at hn
  exact hn

/-- The frequency integral equals the corresponding torus coefficient.
This verifies the sign of the Fourier kernel. -/
theorem coefficient {f : (ι → ℝ) → ℂ} (hf : Continuous f) (hi : Integrable f)
    {F : C(UnitAddTorus ι, ℂ)} (hF : ∀ x, F (pr x) = per f x) (k : ι → ℤ) :
    mFourierCoeff F k = transform f (castVec k) := by
  let g (x : ι → ℝ) := mFourier (-k) (pr x) * f x
  have hc : Continuous g := ((mFourier (-k)).continuous.comp cont_pr).mul hf
  have hg : Integrable g := by
    refine hi.norm.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    simp [g, minus_monomial]
  change (∫ z, mFourier (-k) z * F z ∂Haar ι) = _
  rw [torus_integral ((mFourier (-k)).continuous.mul F.continuous)]
  calc
    _ = ∫ x in box ι, ∑' z : Grid ι, g (z.val + x) := by
      apply setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet _)
      intro x _
      simp only [hF, per, g, pr_add, tsum_mul_left]
    _ = _ := by
      rw [unfold_box g hc hg]
      simp only [transform, g, minus_monomial]

theorem summation {f : (ι → ℝ) → ℂ} (hf : Continuous f) (hi : Integrable f)
    (hm : Majorized f) (hs : Summable fun k : ι → ℤ => transform f (castVec k))
    (x : ι → ℝ) :
    HasSum (fun k : ι → ℤ => transform f (castVec k) * phase (castVec k ⬝ᵥ x))
      (∑' n : ι → ℤ, f (castVec n + x)) := by
  obtain ⟨F, hF⟩ := descend hf hm
  have hc : Summable (mFourierCoeff F) :=
    hs.congr fun k => (coefficient hf hi hF k).symm
  have hh := hasSum_mFourier_series_apply_of_summable hc (pr x)
  rw [hF] at hh
  have he : (∑' n : ι → ℤ, f (castVec n + x)) = per f x :=
    gridEquiv.tsum_eq (fun z : Grid ι => f (z.val + x))
  rw [he]
  exact hh.congr_fun fun k => by rw [smul_eq_mul, coefficient hf hi hF, monomial]

end
end Leech24.Torus
