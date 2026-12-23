import Leech24.ReferenceMeasure

/-!
# Computing the trace from two adjacent powers
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

variable {v : Surface ι} {p b : ℚ} {r c : ℝ}

theorem shape_up (p : ℚ) (hb : Range b) (hv : v ∈ sector ι) :
    shape (p+1) b v = shape p b v/(1-argument b v) := by
  rw [shape,shape,Rat.cast_add,Rat.cast_one,show -((p:ℝ)+1)= -(p:ℝ)+(-1) by ring,
    rpow_add (arg_pos hb hv),rpow_neg_one,div_eq_mul_inv]

theorem Suitable.trace_point (h : Suitable ι p b c r) (hv : v ∈ sector ι) :
    shape p b v * (statistic v / den c r v) =
      c*(shape p b v - r*(b:ℝ)*shape (p+1) b v) := by
  rw [shape_up p h.hb hv]
  have hp : 0 < r + statistic v := add_pos_of_pos_of_nonneg h.hr (statistic_range hv).1
  have ha := arg_pos h.hb hv
  have hc := h.hc
  have he : 1-argument b v = (b:ℝ)*(r+statistic v) := by
    unfold argument; linarith only [h.rel]
  rw [he] at ha ⊢
  have hb : 0 < (b:ℝ) := pos_of_mul_pos_left ha hp.le
  unfold den
  field_simp
  ring

def trace (ι : Type*) [Fintype ι] (p b : ℚ) (c r : ℝ) :=
  c*(1-r*(b:ℝ)*Z ι (p+1) b/Z ι p b)

theorem Suitable.trace_integral (h : Suitable ι p b c r) :
    ∫ v, statistic v / den c r v ∂refLaw ι p b = trace ι p b c r := by
  rw [h.integral,integral_congr_ae (show (fun v => shape p b v * (statistic v / den c r v)) =ᵐ[law ι]
      (fun v => c*(shape p b v - r*(b:ℝ)*shape (p+1) b v)) from
        (law_sector ι).mono fun _ hv => h.trace_point hv),integral_const_mul,
    integral_sub (shape_int h.p0 h.hb) ((shape_int (by linarith only [h.p0] : 0 ≤ p+1) h.hb).const_mul _),
    integral_const_mul]
  unfold trace
  have hp := h.hZ
  change c*(Z ι p b - r*(b:ℝ)*Z ι (p+1) b) / Z ι p b = _
  field_simp

end
end Leech24.Dirichlet
