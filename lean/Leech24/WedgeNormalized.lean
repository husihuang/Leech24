import Leech24.WedgeVolume
import Leech24.MomentNodes

/-!
# The normalized angular expectation in arbitrary dimension
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
open MeasureTheory.Measure

variable {p b : ℚ} {c r z : ℝ}

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem q_power (x : V) (n : ℕ) :
    q x ^ (-((n:ℝ)/2)) = (‖x‖⁻¹)^n := by
  rw [q,rpow_neg (sq_nonneg _),inv_pow,← rpow_natCast_mul (norm_nonneg _)]
  norm_num
  rw [show (2:ℝ)*(n/2) = (n:ℝ) by ring,rpow_natCast]

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
theorem Suitable.cancel (h : Suitable ι p b c r) {v : Surface ι} (hv : v ∈ sector ι)
    (hz : 0 < z) (hd : (p:ℝ) = (Fintype.card ι:ℝ)/2) (x : V) :
    shape p b v * ((z*q x / den c r v)^(-(p:ℝ))) =
      (z*c*(b:ℝ))^(-(p:ℝ)) * (‖x‖⁻¹)^Fintype.card ι := by
  have he : 1-argument b v = (b:ℝ)*(r+statistic v) := by
    unfold argument; linarith only [h.rel]
  have hc := h.hc
  have hr := h.hr
  have hs := (statistic_range hv).1
  have hb : 0 ≤ (b:ℝ) := by exact_mod_cast h.hb.1
  have hh : (1-argument b v)*(z*q x / den c r v) = z*c*(b:ℝ)*q x := by
    rw [he,den]
    field_simp
  rw [shape,← Real.mul_rpow (arg_pos h.hb hv).le
    (div_nonneg (mul_nonneg hz.le (q_nonneg x)) (h.den_pos hv).le),hh,
    Real.mul_rpow (by positivity) (q_nonneg x),hd,q_power]

theorem Suitable.normalized (h : Suitable ι p b c r) (hz : 0 < z)
    (hd : (p:ℝ) = (Fintype.card ι:ℝ)/2) (F : (ι → ℝ) ≃ₗ[ℝ] V) :
    volume.real (wedge F) = volume.real (F '' simplex ι) * ((z*c*(b:ℝ))^(p:ℝ)*Z ι p b) *
      ∫ v, (z*q (F (u v)) / den c r v)^(-(p:ℝ)) ∂refLaw ι p b := by
  have he : (∫ v, shape p b v * (z*q (F (u v)) / den c r v)^(-(p:ℝ)) ∂law ι) =
      (z*c*(b:ℝ))^(-(p:ℝ)) * ∫ v, (‖F (u v)‖⁻¹)^Fintype.card ι ∂law ι := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [law_sector ι] with v hv using h.cancel hv hz hd _
  have hb : 0 < (b:ℝ) := pos_of_mul_pos_left (h.rel.symm ▸ one_pos) (by linarith [h.hr])
  have hc := h.hc
  have hZ := h.hZ
  have hp : 0 < (z*c*(b:ℝ))^(p:ℝ) := by positivity
  rw [wedge_volume,h.integral,he,rpow_neg (by positivity)]
  field_simp

end
end Leech24.Dirichlet
