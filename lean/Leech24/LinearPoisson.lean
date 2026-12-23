import Leech24.Gaussian
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Poisson formula for a general basis and modulation

A is an arbitrary nonsingular real basis matrix in the eigenbasis of
the quadratic form. K is its inverse transpose. Both primal and dual
series are proved summable. The formula includes arbitrary real shifts.
-/
namespace Leech24.Gaussian
noncomputable section
open MeasureTheory Torus Matrix

abbrev Change (ι : Type) [Fintype ι] := (ι → ℝ) ≃L[ℝ] (ι → ℝ)
variable {ι : Type} [Fintype ι]

def Paired (A K : Change ι) := ∀ y x, (K y ⬝ᵥ A x) = (y ⬝ᵥ x)

def volumeFactor (A : Change ι) := |LinearMap.det (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))|

theorem volumeFactor_pos (A : Change ι) : 0 < volumeFactor A :=
  abs_pos.mpr (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

/-- Every nonsingular matrix admits a paired matrix. -/
theorem paired_exists (A : Change ι) : ∃ K : Change ι, Paired A K := by
  classical
  let M := LinearMap.toMatrix' (A.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  have h (y x : ι → ℝ) : (M.vecMulLinear y ⬝ᵥ A x) = (y ⬝ᵥ x) := by
    rw [vecMulLinear_apply, ← dotProduct_mulVec, show M *ᵥ A x = x by
      unfold M
      rw [LinearMap.toMatrix'_mulVec]
      exact A.symm_apply_apply x]
  have hinj : Function.Injective M.vecMulLinear := by
    intro y y' he
    funext i
    have hh := h y (Pi.single i 1)
    rw [he, h] at hh
    simpa using hh.symm
  have hbij := (LinearMap.injective_iff_surjective (f := M.vecMulLinear)).mp hinj
  exact ⟨(LinearEquiv.ofBijective _ ⟨hinj, hbij⟩).toContinuousLinearEquiv, h⟩

theorem map_volume (A : Change ι) :
    Measure.map A volume = ENNReal.ofReal (volumeFactor A)⁻¹ • volume := by
  rw [volumeFactor, ← abs_inv]
  exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

theorem integrable_change {f : (ι → ℝ) → ℂ} (hi : Integrable f) (A : Change ι) :
    Integrable (f ∘ A) := by
  apply Integrable.comp_aemeasurable _ A.continuous.aemeasurable
  rw [map_volume]
  exact hi.smul_measure ENNReal.ofReal_ne_top

theorem integral_change {f : (ι → ℝ) → ℂ} (hf : Continuous f) (A : Change ι) :
    (∫ x, f (A x)) = ((volumeFactor A : ℂ)⁻¹) * ∫ y, f y := by
  rw [← integral_map A.continuous.aemeasurable hf.aestronglyMeasurable, map_volume,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (volumeFactor_pos A).le),
    Complex.real_smul, Complex.ofReal_inv]

variable {A K : Change ι} {z : ι → ℂ}

theorem Paired.swap (h : Paired A K) : Paired K A := by
  intro x y
  rw [dotProduct_comm, h, dotProduct_comm]

theorem Paired.volume (h : Paired A K) : volumeFactor K = (volumeFactor A)⁻¹ := by
  classical
  let B := (A.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  have he : LinearMap.toMatrix' (K : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) =
      (LinearMap.toMatrix' B)ᵀ := by
    ext i j
    rw [LinearMap.toMatrix'_apply, transpose_apply, LinearMap.toMatrix'_apply]
    have ht := h (Pi.single j 1) (A.symm (Pi.single i 1))
    rw [A.apply_symm_apply] at ht
    rw [dotProduct_single, single_dotProduct, one_mul, mul_one] at ht
    simpa [B, ← Pi.single_apply] using ht
  have hB : LinearMap.det B = (LinearMap.det (A : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))⁻¹ :=
    LinearEquiv.det_coe_symm A.toLinearEquiv
  rw [volumeFactor, ← LinearMap.det_toMatrix', he, det_transpose,
    LinearMap.det_toMatrix', hB, abs_inv]
  rfl

theorem Paired.transform {f : (ι → ℝ) → ℂ} (h : Paired A K) (hf : Continuous f)
    (w : ι → ℝ) :
    Torus.transform (f ∘ A) w = (volumeFactor A : ℂ)⁻¹ * Torus.transform f (K w) := by
  let g (x : ι → ℝ) := phase (-(K w ⬝ᵥ x)) * f x
  have hd : Continuous (fun x : ι → ℝ => K w ⬝ᵥ x) :=
    continuous_finset_sum _ fun _ _ => continuous_const.mul (continuous_apply _)
  have hc : Continuous g :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp hd.neg).mul continuous_const)).mul hf
  unfold Torus.transform
  change _ = _ * ∫ x, g x
  rw [← integral_change hc A]
  simp only [g, h _ _, Function.comp_apply]

theorem good.decay_shift (h : good z) (A : Change ι) (y : ι → ℝ) (C : ℂ) :
    ExpDecay (fun x => C * gauss z (A x - y)) := by
  obtain ⟨δ, hd, hb⟩ := h.exists_bound
  apply exp_decay_linear A y (norm_nonneg C) hd
  intro x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (gauss_bound hd hb _) (norm_nonneg C)

theorem good.decay_wave (h : good z) (A : Change ι) (t : ι → ℝ) :
    ExpDecay (wave z t ∘ A) := by
  obtain ⟨δ, hd, hb⟩ := h.exists_bound
  apply exp_decay_linear A 0 zero_le_one hd
  intro x
  simp only [Function.comp_apply, wave, norm_mul, norm_phase, one_mul, sub_zero]
  exact gauss_bound hd hb _

theorem good.summable_shift (h : good z) (A : Change ι) (y : ι → ℝ) :
    Summable fun k : ι → ℤ => gauss z (A (castVec k) - y) := by
  simpa only [one_mul] using (h.decay_shift A y 1).summable

theorem good.summable_wave (h : good z) (A : Change ι) (x t : ι → ℝ) :
    Summable fun n : ι → ℤ => wave z t (A (castVec n) + x) := by
  refine ((h.summable_shift A (-x)).norm.of_norm_bounded ?_)
  intro n
  simp [wave]

/-- No analytic convergence assumptions remain. The dual shift is
negative and the translation phase is positive. -/
theorem Paired.gaussian (h : Paired A K) (hz : good z) (x t : ι → ℝ) :
    HasSum (fun k : ι → ℤ =>
      ((volumeFactor A : ℂ)⁻¹ * prefactor z) *
        (phase (K (castVec k) ⬝ᵥ x) * gauss (dual z) (K (castVec k) - t)))
      (∑' n : ι → ℤ, wave z t (A (castVec n) + x)) := by
  have he (w : ι → ℝ) : Torus.transform (wave z t ∘ A) w =
      ((volumeFactor A : ℂ)⁻¹ * prefactor z) * gauss (dual z) (K w - t) := by
    rw [h.transform (wave_continuous z t), transform_wave hz, mul_assoc]
  have hs : Summable (fun k : ι → ℤ => Torus.transform (wave z t ∘ A) (castVec k)) := by
    simp_rw [he]
    exact (hz.dual_good.decay_shift K t _).summable
  have hp := summation ((wave_continuous z t).comp A.continuous)
    (integrable_change (wave_integrable hz t) A) (hz.decay_wave A t).majorized hs (A.symm x)
  simp only [Function.comp_apply, map_add, A.apply_symm_apply] at hp
  apply hp.congr_fun
  intro k
  have ht := h (castVec k) (A.symm x)
  rw [A.apply_symm_apply] at ht
  rw [ht, he]
  ring

end
end Leech24.Gaussian
