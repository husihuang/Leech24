import Leech24.DirichletPowers

/-!
# A probability law on directions with exact barycentric moments
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

section Weighted
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {g : X → ℝ}

def reweight (ν : Measure X) (g : X → ℝ) :=
  ν.withDensity fun x => ENNReal.ofReal (g x)

theorem reweight_ae {P : X → Prop} (h : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂reweight ν g, P x :=
  (withDensity_absolutelyContinuous _ _).ae_le h

theorem reweight_integral (hg : Measurable g) (hp : ∀ᵐ x ∂ν, 0 ≤ g x) (f : X → ℝ) :
    ∫ x, f x ∂reweight ν g = ∫ x, g x * f x ∂ν := by
  unfold reweight
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul hg.real_toNNReal]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [NNReal.smul_def,Real.coe_toNNReal _ hx,smul_eq_mul]

theorem probability {μ : Measure X} (h : (∫ _ : X, (1:ℝ) ∂μ) = 1) :
    IsProbabilityMeasure μ := by
  constructor
  rw [← ENNReal.toReal_eq_one_iff]
  simpa [integral_const,measureReal_def] using h

end Weighted

def law (ι : Type*) [Fintype ι] := reweight (sphereMeasure ι) density

omit [Nonempty ι] in
theorem law_sector (ι : Type*) [Fintype ι] : ∀ᵐ v ∂law ι, v ∈ sector ι :=
  reweight_ae (sector_ae ι)

theorem law_integral (f : Surface ι → ℝ) :
    ∫ v, f v ∂law ι = ∫ v, density v * f v ∂sphereMeasure ι := by
  apply reweight_integral
  · unfold density; fun_prop
  filter_upwards [sector_ae ι] with v hv
  unfold density
  have := total_pos hv
  positivity

theorem law_power (ι : Type*) [Fintype ι] [Nonempty ι] (k : ℕ) :
    (∫ v, statistic v ^ k ∂law ι) = (moment (Fintype.card ι) k:ℝ) := by
  rw [law_integral,density_power]

instance law_probability (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsProbabilityMeasure (law ι) := by
  apply probability
  simpa [moment,degree,raw_zero,Nat.factorial_ne_zero] using law_power ι 0

theorem law_int_power (ι : Type*) [Fintype ι] [Nonempty ι] (k : ℕ) :
    Integrable (fun v => statistic v ^ k) (law ι) := by
  apply (integrable_const (μ := law ι) (1:ℝ)).mono' (by fun_prop)
  filter_upwards [law_sector ι] with v hv
  rw [Real.norm_of_nonneg (pow_nonneg (statistic_range hv).1 _)]
  exact pow_le_one₀ (statistic_range hv).1 (statistic_range hv).2

end
end Leech24.Dirichlet
