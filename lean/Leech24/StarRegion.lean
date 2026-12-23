import Leech24.BarycentricLaw

/-!
# The radial integral for an open region in the orthant
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem power_ray {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioo 0 r, t^(n-1) = r^n/(n:ℝ) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le hr.le,integral_pow,
    Nat.sub_add_cancel hn,zero_pow hn.ne',sub_zero,← Nat.cast_add_one,Nat.sub_add_cancel hn]

structure Star (s : Set (ι → ℝ)) (d : Surface ι → ℝ) : Prop where
  measurable : MeasurableSet s
  finite : volume s ≠ ⊤
  positive : ∀ v ∈ sector ι, 0 < d v
  radial : ∀ v : Surface ι, ∀ r : ℝ, 0 < r →
    (r • v.val ∈ s ↔ v ∈ sector ι ∧ r < d v / total v)

variable {s : Set (ι → ℝ)} {d : Surface ι → ℝ}

theorem Star.slice (h : Star s d) (v : Surface ι) :
    (∫ r : ℝ in Ioi 0, r^(Fintype.card ι-1)*s.indicator (1 : (ι → ℝ) → ℝ) (r • v.val)) =
      (sector ι).indicator (fun v => (d v / total v)^(Fintype.card ι)/(Fintype.card ι:ℝ)) v := by
  by_cases hv : v ∈ sector ι
  · rw [indicator_of_mem hv]
    trans ∫ r : ℝ in Ioi 0, (Iio (d v / total v)).indicator (fun r => r^(Fintype.card ι-1)) r
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp [indicator,h.radial v r (mem_Ioi.mp hr),hv]
    rw [setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio]
    exact power_ray Fintype.card_pos (div_pos (h.positive v hv) (total_pos hv))
  rw [indicator_of_notMem hv]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
    simp [indicator,h.radial v t (mem_Ioi.mp ht),hv]

theorem Star.volume_eq (h : Star s d) :
    volume.real s = (∫ v, d v ^ Fintype.card ι ∂law ι) / (Fintype.card ι).factorial := by
  have hi : Integrable (s.indicator (1 : (ι → ℝ) → ℝ)) volume :=
    (integrableOn_const h.finite).integrable_indicator h.measurable
  rw [← integral_indicator_one (μ := volume) h.measurable,polar hi,finrank_pi]
  simp_rw [h.slice]
  rw [integral_indicator (sector_open ι).measurableSet,law_integral,← integral_div]
  apply setIntegral_congr_fun (sector_open ι).measurableSet
  intro v hv
  dsimp only
  have ht := total_pos hv
  have hf : 0 < (((Fintype.card ι-1).factorial):ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hn : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [density,← Nat.mul_factorial_pred Fintype.card_pos.ne',Nat.cast_mul]
  field_simp
  rw [← mul_pow,one_div,inv_mul_eq_div]

end
end Leech24.Dirichlet
