import Leech24.OrthantGamma

/-!
# Polar coordinates for real integrals with nonradial integrands
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integrate_ray (k : ℕ) (g : ℝ → ℝ) :
    (∫ t : Ioi (0:ℝ), g t ∂Measure.volumeIoiPow k) =
      ∫ t in Ioi (0:ℝ), t^k * g t := by
  simp only [Measure.volumeIoiPow,ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a => Real.toNNReal (a^k) • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
  · rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hx.out.le _),smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem polar {f : E → ℝ} (h : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ v : sphere (0:E) 1,
      (∫ t : ℝ in Ioi 0, t^(finrank ℝ E-1)*f (t • v.val)) ∂μ.toSphere := by
  let g : sphere (0:E) 1 × Ioi (0:ℝ) → ℝ :=
    f ∘ Subtype.val ∘ (homeomorphUnitSphereProd E).symm
  have hh : g ∘ (homeomorphUnitSphereProd E) = f ∘ Subtype.val := by
    ext x; simp [g]
  have hp := μ.measurePreserving_homeomorphUnitSphereProd
  have hg : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) := by
    rw [← hp.integrable_comp_emb (Homeomorph.measurableEmbedding _),hh]
    exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp h.integrableOn
  trans ∫ x, g x ∂μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))
  · rw [← hp.integral_comp (Homeomorph.measurableEmbedding _) g]
    simp only [g,Function.comp_def,Homeomorph.symm_apply_apply]
    rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
  rw [integral_prod g hg]
  exact integral_congr_ae (Filter.Eventually.of_forall
    fun v => integrate_ray _ (fun t => f (t • v.val)))

end
end Leech24.Dirichlet
