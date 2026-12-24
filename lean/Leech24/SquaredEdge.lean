import Leech24.EdgeSquareBound
import Leech24.LiftedWeight

/-!
# Strict and unsquared edge tests on the two full domains
-/
namespace Leech24.Radial.Edge
noncomputable section
open Module
open scoped RealInnerProductSpace Classical

open Angle
variable {s x M z D β : ℝ}

def original (s x : ℝ) := Real.sqrt (s/2) * (edgeV x ^ (p+1) / edgeU x ^ p)

theorem old (hs : 4 ≤ s ∧ s ≤ 8) : original s (s/4-1) = edgeCost s := by
  rw [edgeCost,if_pos hs,original]

theorem enlarged (hs : 4 ≤ s ∧ s ≤ 8.000004) :
    original s ((s/4-1)/Lifted.fac) = Lifted.edgeFactor s := by
  rw [Lifted.edgeFactor,if_pos hs,original]

theorem square_original (hs : 0 ≤ s) (hx : 0 ≤ x) (hu : x ≤ 1) :
    original s x ^ 2 = s/2 * (edgeV x ^ 25 / edgeU x ^ 23) := by
  obtain ⟨_,hv,_⟩ := Bernstein.signs_H3 hx hu
  have h₁ := edgeU_pos hx
  have h₂ : 0 < edgeV x := by linarith
  rw [original,mul_pow,Real.sq_sqrt (by positivity),div_pow,
    ← Real.rpow_mul_natCast h₂.le,← Real.rpow_mul_natCast h₁.le]
  norm_num [p]

theorem equation_H8 (hs : 0 ≤ s) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hM : 0 < M) (hz : 0 < z) (hD : 0 ≤ D) (hβ : 0 ≤ β) (a : ℝ) :
    s/2 * D^2 * β^2 * (z*edgeV x)^25 * Real.exp (2*a*s) <
      M^2 * edgeU x^23 * z^25 ↔
    D*β*original s x*Real.exp (a*s) < M := by
  have hU := edgeU_pos hx
  have hV : 0 < edgeV x := by linarith only [(Bernstein.signs_H3 hx hu).2.1]
  have h₀ : 0 ≤ original s x := by unfold original;positivity
  have hX : 0 ≤ D*β*original s x*Real.exp (a*s) := by positivity
  have he : (D*β*original s x*Real.exp (a*s))^2 * edgeU x^23 * z^25 =
      s/2 * D^2 * β^2 * (z*edgeV x)^25 * Real.exp (2*a*s) := by
    rw [mul_pow,mul_pow,mul_pow,square_original hs hx hu,
      show 2*a*s= a*s+a*s by ring,Real.exp_add]
    field_simp
  rw [← he,mul_lt_mul_iff_left₀ (pow_pos hz 25),mul_lt_mul_iff_left₀ (pow_pos hU 23)]
  exact sq_lt_sq₀ hX hM.le

end
end Leech24.Radial.Edge
