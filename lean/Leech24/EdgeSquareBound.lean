import Leech24.EdgePiece

/-!
# Removing all fractional powers from the radial edge inequality
-/
namespace Leech24.Radial
noncomputable section
open Module
open scoped RealInnerProductSpace Classical


namespace Edge

open Cert Angle
variable {q t : ℝ} {B : Band} {s : Bool}

open Intermediate

def difference (q u z v M D c e : ℝ) :=
  M^2 * u^23 * z^25 - (c * rate)^2 * (q/2) * D^2 * v^25 * e

theorem edge_square (hl : 4 ≤ q) (hu : q ≤ 8) (c D t z : ℝ) :
    (D * (c*rate*edgeCost q) * Real.exp t)^2 * edgeU (q/4-1)^23 * z^25 =
    (c*rate)^2 * (q/2) * D^2 * (z * edgeV (q/4-1))^25 * Real.exp (2*t) := by
  have hp := edgeU_pos (by linarith : 0 ≤ q/4-1)
  rw [mul_pow,mul_pow,mul_pow (c*rate),cost_square hl hu,two_mul,Real.exp_add]
  generalize edgeU (q/4-1) = u at *
  have hz : u ≠ 0 := hp.ne'
  field_simp

theorem edge_limit {M D c e z u v : ℝ} (hl : 4 ≤ q) (hu : q ≤ 8)
    (hz : 0 < z) (he : Real.exp (2*t) ≤ e)
    (hv : v = z * edgeV (q/4-1)) (hu' : u = edgeU (q/4-1))
    (hm : 0 ≤ M) (hd : 0 ≤ difference q u z v M D c e) :
    D * (c*rate*edgeCost q) * Real.exp t ≤ M := by
  subst u v
  have hp := edgeU_pos (by linarith : 0 ≤ q/4-1)
  obtain ⟨_,hg,_⟩ := Bernstein.signs_H3 (x := q/4-1) (by linarith) (by linarith)
  have hq : 0 < q := by linarith
  have hr : 0 < edgeV (q/4-1) := by linarith
  apply le_of_sq_le_sq _ hm
  apply le_of_mul_le_mul_right _ (pow_pos hp 23)
  apply le_of_mul_le_mul_right _ (pow_pos hz 25)
  rw [edge_square hl hu]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (sub_nonneg.mp hd)

end Edge
end
end Leech24.Radial
