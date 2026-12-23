import Leech24.ReferenceMeasure

/-!
# Equality of the diagonal and off-diagonal reference moments
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

variable {v : Surface ι} {p b : ℚ} {r c : ℝ}

def entry (c r : ℝ) (i j : ι) (v : Surface ι) :=
  u v i * u v j / den c r v

theorem Suitable.den_pos (h : Suitable ι p b c r) (hv : v ∈ sector ι) : 0 < den c r v :=
  div_pos (add_pos_of_pos_of_nonneg h.hr (statistic_range hv).1) h.hc

theorem Suitable.entry_int (h : Suitable ι p b c r) (i j : ι) :
    Integrable (entry c r i j) (refLaw ι p b) := by
  haveI := h.prob
  apply (integrable_const (μ := refLaw ι p b) (c/r)).mono' (by
    apply Measurable.aestronglyMeasurable
    unfold entry den; fun_prop)
  filter_upwards [ref_sector ι p b] with v hv
  unfold entry
  rw [Real.norm_of_nonneg (div_pos (mul_pos (coordinate_pos hv i) (coordinate_pos hv j))
    (h.den_pos hv)).le,den,div_div_eq_mul_div]
  have hh := mul_le_one₀ (coordinate_le hv i) (coordinate_pos hv j).le (coordinate_le hv j)
  have hl := le_add_of_nonneg_right (a := r) (statistic_range hv).1
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left h.hc.le hh) (h.hr.le.trans hl)).trans
    (div_le_div_of_nonneg_left h.hc.le h.hr hl)

theorem Suitable.change (h : Suitable ι p b c r) (e : Equiv.Perm ι) (i j : ι) :
    ∫ v, entry c r (e i) (e j) v ∂refLaw ι p b =
    ∫ v, entry c r i j v ∂refLaw ι p b := by
  simpa only [entry,den,turn_u,turn_stat] using h.invariant e (entry c r i j)

theorem Suitable.diagonal (h : Suitable ι p b c r) (i k : ι) :
    ∫ v, entry c r i i v ∂refLaw ι p b =
    ∫ v, entry c r k k v ∂refLaw ι p b := by
  classical
  simpa using h.change (Equiv.swap k i) k k

theorem Suitable.distinct (h : Suitable ι p b c r) {i j k l : ι} (h₁ : i ≠ j) (h₂ : k ≠ l) :
    ∫ v, entry c r i j v ∂refLaw ι p b =
    ∫ v, entry c r k l v ∂refLaw ι p b := by
  classical
  let e := Equiv.swap i k
  have he : e i = k := Equiv.swap_apply_left _ _
  have hn : k ≠ e j := he ▸ (e.injective.ne h₁)
  have hf := h.change (Equiv.swap (e j) l) k (e j)
  rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hn h₂] at hf
  have hg := h.change e i j
  rw [he] at hg
  exact (hf.trans hg).symm

end
end Leech24.Dirichlet
