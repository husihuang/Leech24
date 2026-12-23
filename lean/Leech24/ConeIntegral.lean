import Leech24.VertexLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tangent estimates for arbitrary probability measures on the simplex
-/
namespace Leech24.Angle
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


open MeasureTheory Real
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The normalized second moments used in both cone formulas. -/
structure Moments (ν : Measure Ω) (s : Finset Node) (a b : ℝ) where
  u : Ω → Nodes
  den : Ω → ℝ
  int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun t => u t i * u t j / den t) ν
  val : ∀ i ∈ s, ∀ j ∈ s, (∫ t, u t i * u t j / den t ∂ν) = if i = j then a else b

def second (s : Finset Node) (a b : ℝ) (G : Edges) :=
  (a-b) * (∑ i ∈ s, G i i) + b * (∑ i ∈ s, ∑ j ∈ s, G i j)

namespace Moments
variable {s : Finset Node} {a b : ℝ} (M : Moments ν s a b) (G : Edges)

def ratio (t : Ω) :=
  ∑ i ∈ s, ∑ j ∈ s, G i j * (M.u t i * M.u t j / M.den t)

theorem integrable : Integrable (M.ratio G) ν :=
  integrable_finset_sum _ fun i hi => integrable_finset_sum _ fun j hj =>
    (M.int i hi j hj).const_mul _

theorem mean : (∫ t, M.ratio G t ∂ν) = second s a b G := by
  unfold ratio
  rw [integral_finset_sum _ (fun i hi => integrable_finset_sum _ fun j hj =>
    (M.int i hi j hj).const_mul (G i j)),second,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ (fun j hj => (M.int i hi j hj).const_mul (G i j))]
  have he j (hj : j ∈ s) : (∫ t, G i j * (M.u t i * M.u t j / M.den t) ∂ν) =
      (if j = i then (a-b)*G i i else 0) + b*G i j := by
    rw [integral_const_mul,M.val i hi j hj]
    by_cases h : i = j
    · subst j; simp only [if_true]; ring
    · rw [if_neg h,if_neg (Ne.symm h)]; ring
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hi,
    Finset.mul_sum]

end Moments

theorem tangent_point {y r z t q d : ℝ} (hy : 0 < y) (hr : 0 < r)
    (hz : 0 < z) (ht : 0 < t) (hq : 0 ≤ q)
    (h : d + q*(log t-log z) ≤ log y - log r) :
    r*(1+d+q) - (r*q/t)*z ≤ y := by
  have hv := log_le_sub_one_of_pos (div_pos hz ht)
  rw [log_div hz.ne' ht.ne'] at hv
  have hu := log_le_sub_one_of_pos (div_pos hy hr)
  rw [log_div hy.ne' hr.ne'] at hu
  have he : 1+d+q-q*(z/t) ≤ y/r := by linarith [mul_le_mul_of_nonneg_left hv hq]
  rw [le_div_iff₀ hr] at he
  exact le_trans (le_of_eq (by ring)) he

theorem tangent_integral [IsProbabilityMeasure ν] {Z Y : Ω → ℝ} {r t q d : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hq : 0 ≤ q)
    (hz : ∀ᵐ x ∂ν, 0 < Z x) (hy : ∀ᵐ x ∂ν, 0 < Y x)
    (iz : Integrable Z ν) (iy : Integrable Y ν)
    (h : ∀ᵐ x ∂ν, d + q*(log t-log (Z x)) ≤ log (Y x) - log r) :
    r*(1+d+q) - (r*q/t)*(∫ x, Z x ∂ν) ≤ ∫ x, Y x ∂ν := by
  have hh := integral_mono_ae
    ((integrable_const (r*(1+d+q))).sub (iz.const_mul (r*q/t))) iy
    (by filter_upwards [hz,hy,h] with x hx h₁ h₂ using tangent_point h₁ hr hx ht hq h₂)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (integrable_const _) (iz.const_mul _),integral_const_mul _ Z,integral_const] at hh
  simpa using hh

end
end Leech24.Angle
