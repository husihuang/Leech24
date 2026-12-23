import Leech24.PolarIntegration
import Leech24.MomentRecurrence

/-!
# Directions in the positive orthant, normalized to sum one
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

abbrev Surface (ι : Type*) [Fintype ι] := sphere (0 : ι → ℝ) 1
def sector (ι : Type*) [Fintype ι] : Set (Surface ι) := {v | ∀ i, 0 < v.val i}
def sphereMeasure (ι : Type*) [Fintype ι] :=
  (volume : Measure (ι → ℝ)).toSphere.restrict (sector ι)

variable {v : Surface ι}

def total (v : Surface ι) := ∑ i, v.val i
def u (v : Surface ι) (i : ι) := v.val i / total v
def statistic (v : Surface ι) := squares Finset.univ (u v)

omit [Nonempty ι] in
theorem sector_open (ι : Type*) [Fintype ι] : IsOpen (sector ι) := by
  rw [sector,setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((continuous_apply i).comp continuous_subtype_val)

theorem total_pos (hv : v ∈ sector ι) : 0 < total v :=
  Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty

theorem coordinate_pos (hv : v ∈ sector ι) (i : ι) : 0 < u v i :=
  div_pos (hv i) (total_pos hv)

theorem sum_coords (hv : v ∈ sector ι) : ∑ i, u v i = 1 := by
  simp only [u,← Finset.sum_div]
  exact div_self (total_pos hv).ne'

theorem coordinate_le (hv : v ∈ sector ι) (i : ι) : u v i ≤ 1 := by
  simpa only [sum_coords hv] using Finset.single_le_sum
    (f := u v) (fun j _ => (coordinate_pos hv j).le) (Finset.mem_univ i)

theorem statistic_range (hv : v ∈ sector ι) : statistic v ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => pow_le_of_le_one
    (coordinate_pos hv i).le (coordinate_le hv i) (by decide : (2:ℕ) ≠ 0))).trans (sum_coords hv).le

omit [Nonempty ι] in
theorem stat_normal (v : Surface ι) :
    statistic v = squares Finset.univ v.val / (total v)^2 := by
  simp [statistic,squares,u,div_pow,Finset.sum_div]

omit [Nonempty ι] in
theorem sector_ae (ι : Type*) [Fintype ι] :
    ∀ᵐ v ∂sphereMeasure ι, v ∈ sector ι := ae_restrict_mem (sector_open ι).measurableSet

omit [Nonempty ι] in
@[fun_prop] theorem cont_total : Continuous (total (ι := ι)) := by unfold total; fun_prop

omit [Nonempty ι] in
@[fun_prop] theorem measurable_u (i : ι) : Measurable (fun v : Surface ι => u v i) := by
  unfold u
  exact (measurable_pi_apply i |>.comp measurable_subtype_coe).div cont_total.measurable

omit [Nonempty ι] in
@[fun_prop] theorem measurable_stat : Measurable (statistic (ι := ι)) := by
  unfold statistic squares
  fun_prop

end
end Leech24.Dirichlet
