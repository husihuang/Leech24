import Leech24.SectorInvariant
import Leech24.ReferenceBounds

/-!
# The weighted angular probability measures
-/
namespace Leech24.Dirichlet
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real Set Metric
variable {ι : Type*} [Fintype ι] [Nonempty ι]

variable {v : Surface ι} {p b : ℚ} {r c : ℝ}

structure Suitable (ι : Type*) [Fintype ι] (p b : ℚ) (c r : ℝ) : Prop where
  p0 : 0 ≤ p
  hb : Range b
  hZ : 0 < Z ι p b
  hc : 0 < c
  hr : 0 < r
  rel : (b:ℝ)*(1+r) = 1

def coeff (ι : Type*) [Fintype ι] (p b : ℚ) (v : Surface ι) := shape p b v / Z ι p b

def refLaw (ι : Type*) [Fintype ι] (p b : ℚ) := reweight (law ι) (coeff ι p b)

def den (c r : ℝ) (v : Surface ι) := (r+statistic v)/c

omit [Nonempty ι] in
theorem ref_sector (ι : Type*) [Fintype ι] (p b : ℚ) : ∀ᵐ v ∂refLaw ι p b, v ∈ sector ι :=
  reweight_ae (law_sector ι)

theorem Suitable.integral (h : Suitable ι p b c r) (f : Surface ι → ℝ) :
    ∫ v, f v ∂refLaw ι p b = (∫ v, shape p b v*f v ∂law ι) / Z ι p b := by
  unfold refLaw
  rw [reweight_integral,← integral_div]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun v => by unfold coeff; ring)
  · unfold coeff; fun_prop
  filter_upwards [law_sector ι] with v hv
  exact (div_pos (shape_pos p h.hb hv) h.hZ).le

theorem Suitable.prob (h : Suitable ι p b c r) : IsProbabilityMeasure (refLaw ι p b) := by
  apply probability
  rw [h.integral]
  simp only [mul_one]
  exact div_self h.hZ.ne'

theorem Suitable.invariant (h : Suitable ι p b c r) (e : Equiv.Perm ι) (f : Surface ι → ℝ) :
    ∫ v, f (turn e v) ∂refLaw ι p b = ∫ v, f v ∂refLaw ι p b := by
  rw [h.integral,h.integral,law_integral,law_integral]
  have he := (sector_preserve e).integral_comp (turns e).measurableEmbedding
    (fun v => density v * (shape p b v * f v))
  simp only [density,shape,argument,turn_stat,turn_total] at he
  exact congrArg (· / Z ι p b) he

theorem v_suitable : Suitable (Fin 24) 12 (1/2) 1 1 :=
  ⟨by norm_num,by decide +kernel,v_pos,by norm_num,by norm_num,by norm_num⟩

theorem e_suitable : Suitable (Fin 23) (23/2) (2/3) (24/25) (1/2) :=
  ⟨by norm_num,by decide +kernel,e_pos,by norm_num,by norm_num,by norm_num⟩

end
end Leech24.Dirichlet
